# The maximum area avoiding integer distances in a disk

Xiru An · [JSP-000793](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000793) · [Erdős 953](https://www.erdosproblems.com/953)

[Article](paper/disk.pdf) · [Offline reader](reader.html) · [Lean entry point](lean/Paper.lean) · [Proof index](INDEX.md) · [Theorem types and axiom checks](audit.log) · [Kernel replay](replay.log)

For every radius R ≥ 0 the largest admissible Lebesgue area is the sum of a nonnegative series. At stage j take n = 2^(j+3) and m = floor(nR). Enumerate the finite subsets passing the integer tests on page 1. The highest occupied digit in their weighted count, divided by n², gives the partial sum. Any maximizing sequence of admissible Borel sets in the open disk has a subsequence converging in symmetric difference to an admissible maximizer.

## Formal coverage

| Paper | Declaration in the JSP793 namespace |
| --- | --- |
| A. Equality, nonnegativity, convergence, attainment and comparison with every competitor | [Paper.maximum](lean/Paper.lean#L70) |
| B. Every partial sum is an admissible area, with a finite square witness in the open disk | [Paper.realization](lean/Paper.lean#L102) and [Paper.squares](lean/Paper.lean#L94) |
| B. Uniform convergence from below on bounded radius intervals | [Paper.uniform](lean/Paper.lean#L110) |
| C. Subsequential compactness of maximizing sequences in the open disk | [Max.maximizing_compact](lean/JSP793/Maximum.lean#L32) |
| D. Exact value πR² for 0 ≤ R ≤ 1/2 | [small_any_disk](lean/JSP793/AnyDisk.lean#L63) |

The exact series uses Mesh.digit. Mesh.digit_eq identifies this integer with the largest size of a passing subset. Paper.double_value and Mesh.double explain the monotonicity without interpolating radii. M is defined as a supremum for the proof. Neither Paper.stage nor Paper.term refers to that supremum.

The sole mathematical dependency outside the project is Mathlib and its pinned dependencies. The article makes no claim of an explicit convergence rate, efficient algorithm, priority or acceptance by the prize. It omits the earlier paper-only numerical error estimate and the separate asymptotic study.

## Reproduction

Install elan, Git and Python 3.10 or later. From the root of the unpacked directory run

```sh
bash verify.sh
```

The script gets the Mathlib cache, builds Paper, regenerates the declaration index and audit, and replays all project modules in the proof dependency graph. Reproduction requires network access for any missing dependencies. The package excludes the toolchain, local package cache and generated object files.

The [audit script](audit.py) reads all 20 Lean reference lines from the Typst source, resolves their 59 distinct declarations, prints their types and checks the reported axiom sets. [Audit.lean](lean/Audit.lean) contains the generated Lean commands. The build uses Lean 4.27.0 and Mathlib v4.27.0. [Replay.lean](lean/Replay.lean) uses Lean's own kernel in a fresh environment loaded with dependencies. This is a second pass with the same kernel. It trusts the installed dependencies. The theorem statements are formal. Matching each natural-language claim to those statements remains a mathematical review task.

To typeset the article again, install the Python package typst==0.15.2 and Libertinus Serif, then run `python3 paper/render.py`. See [disk.typ](paper/disk.typ) for the article source.

Xiru An used OpenAI Codex for research, writing and formalization.
