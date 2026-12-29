# Verification of JSP-000793

Use Lean 4.27.0 via elan, Git, Python 3 and curl. The Mathlib revision is pinned in [lake-manifest.json](lake-manifest.json). In a clean checkout, run

```sh
cd lean
bash verify.sh
```

The individual steps are in [verify.sh](verify.sh). For a new build, use a fresh checkout of the same commit. The setup script [fetch_upper.py](fetch_upper.py) verifies SHA-256 digests of ten external source files, including the upstream root module. It stops if local content differs. It fetches only missing files. The external files and generated build products are excluded from Git.

## Dependencies and contributions

[Allen Graham Hart’s Erdős 953 project](https://github.com/AllenGrahamHart/FormalConjectures-Bench/tree/0d031f7212150df788f4fa38c26cfc3fc729f3d0/formalizations/erdos953) supplies the Euclidean plane definitions and the analytical upper bounds. The pinned source files are compiled locally without edits. The upstream theorems used here are `PoissonKernelCircleAverageFormulaPos_residue`, `K_besselPoissonFormula_of_circleAverageFormulaPos`, `robust_finite_bound_from_poisson` and `admissible_area_le_of_robust_bound`. Their namespace is `Erdos953Formalization`. The upstream project’s unused formal-conjectures dependency is unnecessary for these modules.

The construction, scale and open-disk arguments in this repository are in the namespace `JSP793`. They use the recursive proof in Section 5. The proofs establish the growth estimates and the explicit packing lower bound. The particular rectangles of Sections 1–2 and the separate integral computation in Section 3 are expository alternatives.

| File | Main step |
| --- | --- |
| [Geometry](JSP793/Geometry.lean) | Convert the squared-distance estimates into clearance from every integer. |
| [Tree](JSP793/Tree.lean) | Separate labels by their first differing digit, then count the translated children. |
| [Grid](JSP793/Grid.lean) | Construct the terminal grids and prove the recursion at all depths. |
| [Scale](JSP793/Scale.lean) | Embed in Euclidean space, select a depth and control the exponential loss. |
| [Extrema](JSP793/Extrema.lean) | Define open-disk suprema, transfer upper bounds and thicken a packing into a measurable set. |
| [Solution](Solution.lean) | Prove the paper’s quantitative and asymptotic statements, including attainment of the finite packing maximum. |
| [Audit](Audit.lean) | Print definitions, target types and transitive axiom dependencies. |
