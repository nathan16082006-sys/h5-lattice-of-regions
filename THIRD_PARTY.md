# Third-party material and dependencies

*Research Preview — 29 November 2026.*

**This repository does not redistribute any third-party source code, binaries, fonts, figures or publication text.** Everything listed below is either fetched by the user's own tooling from its original distributor, installed separately, or merely *cited*. Nothing in this repository grants any right over third-party material; each item remains under its own licence, which you must read and comply with yourself.

## Fetched at build time (not included)

The Lean project pins its dependencies in `supplement/formalization/lean/lake-manifest.json`; Lake downloads them from their upstream repositories. Licences below were read from the `LICENSE` files of the pinned checkouts when the package was prepared, and should be re-checked by the maintainer before publication.

| Component | Pinned revision / version | Licence found upstream |
|---|---|---|
| Lean 4 toolchain (`lean`, `lake`, bundled `leanchecker`, `leanexport`, `nanoda_bin`, …) | `leanprover/lean4:v4.36.0` (see `lean-toolchain`) | Apache-2.0 (its own `LICENSE`); the toolchain also bundles components listed in its `LICENSES/` directory |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Apache-2.0 |
| Batteries | see `lake-manifest.json` | Apache-2.0 |
| Aesop | see `lake-manifest.json` | Apache-2.0 |
| Qq | see `lake-manifest.json` | Apache-2.0 |
| plausible | see `lake-manifest.json` | Apache-2.0 |
| LeanSearchClient | see `lake-manifest.json` | Apache-2.0 |
| import-graph | see `lake-manifest.json` | Apache-2.0 |
| ProofWidgets4 | see `lake-manifest.json` | Apache-2.0 |
| Cli (Lean) | see `lake-manifest.json` | MIT |
| Mathlib pre-built cache (`lake exe cache get`) | downloaded from `cache.mathlib.org` | subject to the Mathlib project's terms |

The Lean sources in this repository `import Mathlib`; they contain no copied Mathlib code.

## Installed separately by the user

* **elan** (Lean version manager) — used to install the pinned toolchain.
* **TeX Live / `pdflatex`, `bibtex`** and the packages loaded by the manuscript (`lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `caption`, `microtype`, `geometry`, `hyperref`). These are distributed under their own licences (largely LPPL). The compiled `manuscript.pdf` embeds subsets of the Latin Modern and AMS fonts, which are redistributable under their respective font licences; the maintainer should confirm this before choosing a licence for the PDF.
* **Python 3** (standard library only for all exact verifiers). **NumPy** is optional and only used by part H of `audit_neon_proof.py`, which was not run for this release.

## Cited, not included

`manuscript/references.bib` and the compiled bibliography contain bibliographic metadata (authors, titles, journals, DOIs) for six published works: Björner–Edelman–Ziegler (1990), Edelman–Reiner (1993), Giordani–Mücksch–Röhrle–Schmitt (2026), Bellamy–Craw–Rayan–Schedler–Weiss (2024), Reading (2016), and Dermenjian–Hohlweg–McConville–Pilaud (2022). No text, figure or table from these works is reproduced. The hyperpolygonal arrangement H₅ is due to Edelman and Reiner; this repository's contribution concerns its region posets only (see the manuscript's novelty and priority caveats).

## Data and logs

* `supplement/formalization/certificate-input/h5-data.zip` contains two JSON files (`h5_certificate.json`, `h5_derivations.json`) generated within this project by AI agents; they contain no third-party data.
* The files under `supplement/formalization/recorded-results/` and `supplement/exact-checks/` are tool output produced by this project's own runs. Log lines that echo tool names or Mathlib declaration names are factual output, not redistributed code.

## Generative-AI outputs

The mathematical text, code, data and logs were produced by AI agents under human supervision (see `CONTRIBUTIONS.md`). The legal status of AI-generated content, and the terms of service of the AI providers involved, vary by jurisdiction and over time. The licences of this repository apply only to the extent that the corresponding rights exist and can be granted, and no exclusive right is claimed over unprotectable AI-generated output or over mathematical facts and results (see `LICENSING.md`).
