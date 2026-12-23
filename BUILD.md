# Build the preprint

The current manuscript is [paper.tex](paper.tex). It uses the unmodified [JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with the preprint option. This is an independent manuscript. Its formatting does not imply submission, acceptance or endorsement.

## Rebuild from a fresh checkout

The tested environment used Tectonic 0.17.0 on PATH and Python 3.11 or newer with the versions in [requirements-paper.txt](requirements-paper.txt). The paper build needs no model files, training libraries, Lean installation or Typst. From the repository root, in a Python environment of your choice, run

```sh
python -m pip install -r requirements-paper.txt
python -B fetch_style.py
python -B build.py paper.tex --output rebuilt.pdf
python -B check_pdf.py rebuilt.pdf
```

The second command downloads the [pinned jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) from the official repository and checks SHA-256 `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. You can instead supply the same file beside the source, preserving LF line endings. The helper verifies any existing file without overwriting it. The upstream style is not redistributed in this repository. It retains its own notices.

Tectonic may download missing TeX components on the first build. With the style present and the TeX cache populated, add `--cached` to the build command for offline use. The build uses temporary directories and defaults to `SOURCE_DATE_EPOCH=1797984000` for this edition. Using `--output rebuilt.pdf` leaves the archived [paper.pdf](paper.pdf) and [SHA256SUMS](SHA256SUMS) intact. Running `python -B build.py` without options replaces the PDF after a successful build.

The 26-page PDF was checked for empty author metadata, embedded fonts, text boundaries, missing pages and centered page numbers. The source uses numbered sections, theorem environments, linked author-year citations and ten tables. Inspect the rendered pages when changing the source or engine. TeX resources and engine versions can affect the output bytes. The PDF checker does not validate the mathematics. See [FORMAL.md](FORMAL.md) for the exact Lean coverage and [README.md](README.md) for the offline numerical checks.

## Earlier edition and credit

The [v1.0.0 paper](https://github.com/Myles-Li/short-menu-attention/blob/v1.0.0/paper.pdf) corresponds to the retained [Typst source](paper.typ). See the [original build instructions](https://github.com/Myles-Li/short-menu-attention/tree/v1.0.0#rebuild-the-paper) for that edition.

The AI4Math starter and the local build and PDF checking helpers use the MIT terms in [STYLE-LICENSE](STYLE-LICENSE). This edition fixes the default build date. The paper, source text and tables use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [attribution and licensing notes](README.md#attribution-and-licenses) for the complete scope.
