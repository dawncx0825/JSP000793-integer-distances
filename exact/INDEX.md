# Paper to Lean index

All names are relative to JSP793. The line number follows the source file. The [full transcript](audit.log) prints the theorem types and axiom dependencies. These checks validate the formal declarations. The prose correspondence needs human review.

## 1. The problem and the formula

| Block | Declaration | Source |
| --- | --- | --- |
| 1 | `Paper.maximum` | [Paper.lean L70](lean/Paper.lean#L70) |
| 2 | `Paper.realization` | [Paper.lean L102](lean/Paper.lean#L102) |
| 2 | `Paper.squares` | [Paper.lean L94](lean/Paper.lean#L94) |
| 2 | `Paper.uniform` | [Paper.lean L110](lean/Paper.lean#L110) |
| 3 | `Max.maximizing_compact` | [Maximum.lean L32](lean/JSP793/Maximum.lean#L32) |
| 4 | `small_any_disk` | [AnyDisk.lean L63](lean/JSP793/AnyDisk.lean#L63) |

## 2. Finite approximations

| Block | Declaration | Source |
| --- | --- | --- |
| 1 | `disk_areas` | [AnyDisk.lean L18](lean/JSP793/AnyDisk.lean#L18) |
| 1 | `area_zero` | [Disk.lean L24](lean/JSP793/Disk.lean#L24) |
| 1 | `bounded` | [Disk.lean L29](lean/JSP793/Disk.lean#L29) |
| 1 | `small_disk` | [Uniform.lean L13](lean/JSP793/Uniform.lean#L13) |
| 1 | `small_any_disk` | [AnyDisk.lean L63](lean/JSP793/AnyDisk.lean#L63) |
| 2 | `Mesh.index_iff` | [Graph.lean L44](lean/JSP793/Graph.lean#L44) |
| 2 | `Mesh.near` | [Graph.lean L75](lean/JSP793/Graph.lean#L75) |
| 2 | `Mesh.region_meas` | [Graph.lean L87](lean/JSP793/Graph.lean#L87) |
| 2 | `Mesh.region_area` | [Graph.lean L90](lean/JSP793/Graph.lean#L90) |
| 3 | `Mesh.valid_radius` | [Encoding.lean L8](lean/JSP793/Encoding.lean#L8) |
| 3 | `Mesh.valid_gap` | [Encoding.lean L16](lean/JSP793/Encoding.lean#L16) |
| 3 | `Mesh.change_dist` | [Encoding.lean L42](lean/JSP793/Encoding.lean#L42) |
| 3 | `Mesh.winner` | [Graph.lean L26](lean/JSP793/Graph.lean#L26) |
| 3 | `Mesh.safe_region` | [Encoding.lean L54](lean/JSP793/Encoding.lean#L54) |
| 4 | `Mesh.margins` | [Limit.lean L8](lean/JSP793/Limit.lean#L8) |
| 4 | `Mesh.site_bound` | [Encoding.lean L83](lean/JSP793/Encoding.lean#L83) |
| 4 | `Mesh.pair_guard` | [Encoding.lean L96](lean/JSP793/Encoding.lean#L96) |
| 4 | `Mesh.cover` | [Limit.lean L44](lean/JSP793/Limit.lean#L44) |
| 5 | `Mesh.eventual_lower` | [Limit.lean L88](lean/JSP793/Limit.lean#L88) |
| 5 | `Mesh.exact_area` | [Limit.lean L106](lean/JSP793/Limit.lean#L106) |

## 3. The series and its partial sums

| Block | Declaration | Source |
| --- | --- | --- |
| 1 | `Mesh.digit_eq` | [Refine.lean L13](lean/JSP793/Refine.lean#L13) |
| 1 | `Paper.stage_eq` | [Paper.lean L24](lean/Paper.lean#L24) |
| 2 | `Mesh.alpha_mono` | [Refine.lean L30](lean/JSP793/Refine.lean#L30) |
| 2 | `Mesh.child_injective` | [Refine.lean L42](lean/JSP793/Refine.lean#L42) |
| 2 | `Mesh.child_dist` | [Refine.lean L47](lean/JSP793/Refine.lean#L47) |
| 2 | `Mesh.double` | [Refine.lean L62](lean/JSP793/Refine.lean#L62) |
| 3 | `Paper.double_value` | [Paper.lean L27](lean/Paper.lean#L27) |
| 3 | `Paper.term_nonneg` | [Paper.lean L44](lean/Paper.lean#L44) |
| 3 | `Paper.telescope` | [Paper.lean L53](lean/Paper.lean#L53) |
| 3 | `Paper.sum_eq` | [Paper.lean L63](lean/Paper.lean#L63) |
| 3 | `Paper.squares` | [Paper.lean L94](lean/Paper.lean#L94) |
| 4 | `annulus` | [Uniform.lean L25](lean/JSP793/Uniform.lean#L25) |
| 4 | `uniform_disk` | [Uniform.lean L47](lean/JSP793/Uniform.lean#L47) |
| 4 | `Paper.uniform` | [Paper.lean L110](lean/Paper.lean#L110) |

## 4. Weak limits and circular averages

| Block | Declaration | Source |
| --- | --- | --- |
| 1 | `Max.flag_disk` | [Maximum.lean L15](lean/JSP793/Maximum.lean#L15) |
| 1 | `Max.flag_mass` | [Maximum.lean L22](lean/JSP793/Maximum.lean#L22) |
| 1 | `Max.seq_weak` | [Weak.lean L32](lean/JSP793/Weak.lean#L32) |
| 1 | `Max.compact_disk` | [Smoothing.lean L30](lean/JSP793/Smoothing.lean#L30) |
| 2 | `Max.weak_ac` | [Tests.lean L10](lean/JSP793/Tests.lean#L10) |
| 2 | `Max.test_global` | [Smoothing.lean L47](lean/JSP793/Smoothing.lean#L47) |
| 3 | `Max.arc_len` | [Chord.lean L33](lean/JSP793/Chord.lean#L33) |
| 3 | `Max.arc_zero` | [Chord.lean L40](lean/JSP793/Chord.lean#L40) |
| 3 | `Max.decode` | [Chord.lean L77](lean/JSP793/Chord.lean#L77) |
| 3 | `Max.smooth_decoder` | [Chord.lean L99](lean/JSP793/Chord.lean#L99) |
| 3 | `Max.chord_ac` | [Chord.lean L115](lean/JSP793/Chord.lean#L115) |
| 4 | `Max.square_avg` | [Arc.lean L49](lean/JSP793/Arc.lean#L49) |
| 4 | `Max.twice_b` | [Arc.lean L34](lean/JSP793/Arc.lean#L34) |
| 4 | `Max.smooth_limit` | [Smoothing.lean L61](lean/JSP793/Smoothing.lean#L61) |

## 5. Attainment and pointwise avoidance

| Block | Declaration | Source |
| --- | --- | --- |
| 1 | `Max.arc_zero_avg` | [Forbidden.lean L21](lean/JSP793/Forbidden.lean#L21) |
| 1 | `Max.no_overlap` | [Forbidden.lean L35](lean/JSP793/Forbidden.lean#L35) |
| 2 | `Max.core` | [Density.lean L17](lean/JSP793/Density.lean#L17) |
| 2 | `Max.arc_cont` | [Chord.lean L19](lean/JSP793/Chord.lean#L19) |
| 2 | `Max.close_shift` | [Density.lean L41](lean/JSP793/Density.lean#L41) |
| 2 | `Max.cb_area` | [Density.lean L9](lean/JSP793/Density.lean#L9) |
| 2 | `Max.overlap` | [Density.lean L53](lean/JSP793/Density.lean#L53) |
| 3 | `Max.maximizing_compact` | [Maximum.lean L32](lean/JSP793/Maximum.lean#L32) |
| 3 | `Max.attain` | [Maximum.lean L119](lean/JSP793/Maximum.lean#L119) |
| 3 | `disk_areas` | [AnyDisk.lean L18](lean/JSP793/AnyDisk.lean#L18) |
| 3 | `Paper.maximum` | [Paper.lean L70](lean/Paper.lean#L70) |
