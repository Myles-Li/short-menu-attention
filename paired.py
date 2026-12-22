"""Paired outcomes for deterministic book selectors, counting each seed pair once."""
import csv
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import mean

EPS = 1e-7
CELLS = [("pythia", "256"), ("pythia", "1024"), ("smol", "256"), ("smol", "1024")]


def records(root):
    """Validate the pairing independently of the original CSV row order."""
    groups = defaultdict(lambda: defaultdict(dict))
    with (root / "rows.csv").open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["task"] != "book" or row["method"] not in ("short", "jump", "oracle"):
                continue
            key = tuple(row[k] for k in ("model", "n", "book", "row"))
            seed = row.pop("seed")
            bucket = groups[key][row["method"]]
            assert seed not in bucket, (key, seed)
            bucket[seed] = row
    books = {"98", "120", "2701", "174", "1260", "1400"}
    assert set(groups) == {(model, n, b, str(i)) for model, n in CELLS
                           for b in books for i in range(4)}
    cases = {}
    for key, group in groups.items():
        assert set(group) == {"short", "jump", "oracle"}
        for copies in group.values():
            assert set(copies) == {"71", "202"} and copies["71"] == copies["202"], key
        case = {method: copies["71"] for method, copies in group.items()}
        for field in ("keys", "target", "dense_hit", "dense_nll"):
            assert len({row[field] for row in case.values()}) == 1, (key, field)
        assert int(case["short"]["keys"]) == int(key[1]) // 32
        cases[key] = case
    return cases


def diff(case, method, field):
    return float(case[method][field]) - float(case["short"][field])


def sign(x):
    return int(x > EPS) - int(x < -EPS)


def report(cases):
    print("Deterministic book cases after checking seed equality:", len(cases))
    print("Threshold for mass and NLL differences:", EPS)
    for method in ("jump", "oracle"):
        print(method, "minus short")
        counts = Counter((sign(diff(c, method, "mass")), sign(diff(c, method, "nll")))
                         for c in cases.values())
        print("mass change / NLL lower, tied, higher")
        for i, label in [(1, "higher"), (0, "tied"), (-1, "lower")]:
            print(label, *(counts[i, j] for j in (-1, 0, 1)))
        changes = Counter(int(diff(c, method, "hit")) for c in cases.values())
        print("top-one hit gained, unchanged, lost", *(changes[i] for i in (1, 0, -1)))
        print("mean mass change, mean NLL change (nats)",
              *(f"{mean(diff(c, method, f) for c in cases.values()):.7f}" for f in ("mass", "nll")))
    print("jump minus short: cell, mass change, mass change omitting cell, hit count change")
    for cell in CELLS:
        inside = [c for key, c in cases.items() if key[:2] == cell]
        outside = [c for key, c in cases.items() if key[:2] != cell]
        print(*cell, *(f"{mean(diff(c, 'jump', 'mass') for c in part):.7f}"
                       for part in (inside, outside)),
              sum(int(diff(c, "jump", "hit")) for c in inside))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    report(records(Path(sys.argv[1] if len(sys.argv) > 1 else "results")))
