"""Fetch the exact upstream JMLR style without replacing local files."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

from build import STYLE_SHA, STYLE_URL, verify_style


def main():
    root = Path(__file__).resolve().parent
    path = root / "jmlr2e.sty"
    if path.is_symlink():
        raise SystemExit("Expected a regular style file.")
    if not path.exists():
        with urlopen(STYLE_URL, timeout=45) as response:
            data = response.read(1024 * 1024)
        if sha256(data).hexdigest() != STYLE_SHA:
            raise SystemExit("Unexpected style digest. Nothing was written.")
        with path.open("xb") as output:
            output.write(data)
    verify_style(root)
    print("Verified jmlr2e.sty", STYLE_SHA)


if __name__ == "__main__":
    main()
