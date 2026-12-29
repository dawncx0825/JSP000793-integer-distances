# The maximum area avoiding integer distances in a disk

Xiru An · [JSP-000793](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000793) · [Erdős 953](https://www.erdosproblems.com/953)

[Prescribed-radius paper](exact/paper/disk.pdf) · [Main Lean theorem](exact/lean/Paper.lean#L70-L91) · [Theorem index](exact/INDEX.md) · [Reproduction](exact/README.md#reproduction)

Theorem A gives a nonnegative series for the maximum admissible area at every radius. It proves attainment and bounds every competitor. Theorems B and C establish finite square witnesses for partial sums, uniform convergence and subsequential compactness. Corollary D covers the small-disk case.

The paper and its standalone Lean project are in [exact/](exact). To check the submission from this repository root, run `bash exact/verify.sh`. The earlier growth estimates below have a separate build and dependencies.

## Interleaved rectangles and integer distances in the plane

Xiru An · [JSP-000793](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0701-0800.md#JSP-000793) · [Erdős 953](https://www.erdosproblems.com/953) · [Erdős 466](https://www.erdosproblems.com/466)

[Paper](paper/distances.pdf) · [Typst source](paper/distances.typ) · [Finite checks](paper/verify.py) · [Check output](paper/verify.log)

## Results

In the open Euclidean disk of radius $R$, let $M(R)$ denote the supremum of Lebesgue areas of measurable sets with no positive integer distance. Let $N(R,\delta)$ denote the largest cardinality of a finite set for which every distance between distinct points is at least $\delta$ away from every integer, including zero.

For every fixed $A>0$, as $R$ tends to infinity,

$$M(R)\asymp\sqrt R,\qquad N(R,\delta)\asymp_A \delta^{-2}\sqrt R\qquad (0<\sqrt\delta\log R\le A).$$

The explicit estimate for $R\ge81000$ and $0<\delta\le10^{-8}$ is

$$N(R,\delta)\ge \frac{10^{-8}}{9\sqrt{1000}}\,\delta^{-2}\sqrt R\exp(-301\sqrt\delta\log R).$$

The construction interleaves row digits and copy digits at each horizontal scale. In Sections 1–2, all rectangle widths are comparable to the inverse square of the logarithm of the radius. Section 4 varies the scale to allow larger spacings. Section 5 gives a recursive version with a separate integer rounding at each level.

## Scope and provenance

The area order already follows from [Chojecki’s upper bound](https://www.ulam.ai/research/erdos953-short.pdf) and the [ProofMesh lower bound](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10137). This work supplies an alternative construction and a quantitative packing bound. The exact area function, sharp leading constant and optimal exponent for fixed small spacing remain unresolved here. The JSP catalog asks for the largest area in a given disk. Whether an order estimate satisfies the catalog question requires mathematical review.

## Reproduction of the paper

From the repository root, use Python 3 with the Python package `typst==0.15.2` and the Libertinus Serif font.

```sh
python3 paper/render.py
python3 paper/verify.py
```

The second command uses only the standard library. Run with assertions enabled. It checks 33,583,004 unordered pairs of rectangles over depths 1–3 and 8,256 level bounds through depth 128. These checks cover the fixed-base construction. The all-depth arguments are in the paper.

## Lean 4 verification

[Proof entry](lean/Solution.lean) · [Build and proof map](lean/README.md) · [Axiom audit](lean/axioms.log)

| Statement | Lean declaration |
| --- | --- |
| Area order for every real radius at least 1000 | `JSP793.area_order` |
| Uniform packing order for every fixed positive bound on the product of square-root spacing and log radius | `JSP793.uniform_order` |
| Explicit exponential lower bound, already for radii at least 1000 | `JSP793.lower_N` |
| Attainment of the finite packing maximum for radii at least 1 and spacings strictly between 0 and 1/10 | `JSP793.packing_max` |

Run `bash lean/verify.sh` from a fresh checkout with elan, curl, Git and Python 3. The build fetches and verifies [Allen Graham Hart’s upper-bound development](https://github.com/AllenGrahamHart/FormalConjectures-Bench/tree/0d031f7212150df788f4fa38c26cfc3fc729f3d0/formalizations/erdos953) at a pinned revision. This external work is credited to its author. The new lower-bound and open-disk proofs do not import a third-party lower bound.

Xiru An ([@dawncx0825](https://github.com/dawncx0825)) developed this project with OpenAI Codex assistance in mathematical research, writing, formalization and verification.
