import JSP793.Weak
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1000000

variable {μ : Measure Plane} [IsFiniteMeasure μ]

lemma weak_ac {u : ℕ → Fn} {f : Fn} (hu : ∀ n, UnitFn (u n)) (hf : UnitFn f)
    (ht : ∀ g : Fn, MemLp g 2 μ → Tendsto (fun n => ∫ x, u n x * g x ∂μ) atTop
      (𝓝 (∫ x, f x * g x ∂μ))) (ν : Measure Plane) [IsFiniteMeasure ν] (hac : ν ≪ μ) :
    Tendsto (fun n => ∫ x, (u n x - f x) ∂ν) atTop (𝓝 0) := by
  let g : Fn := fun x => (ν.rnDeriv μ x).toReal
  have gm : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have gi : Integrable g μ := by
    simpa [IntegrableOn,g] using (Measure.integrableOn_toReal_rnDeriv (ν:=μ)
      (measure_lt_top ν univ).ne)
  have gp (x) : 0 ≤ g x := ENNReal.toReal_nonneg
  let d (n : ℕ) (x : Plane) := u n x - f x
  have dm (n) : Measurable (d n) := (hu n).meas.sub hf.meas
  have db (n x) : ‖d n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]; unfold d
    constructor <;> linarith [(hu n).le x,(hu n).pos x,hf.le x,hf.pos x]
  let b (m : ℕ) (x : Plane) := min (g x) (m:ℝ)
  have bm (m) : Measurable (b m) := gm.min measurable_const
  have bl (m) : MemLp (b m) 2 μ := by
    refine MemLp.of_bound (bm m).aestronglyMeasurable (m:ℝ) (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (gp x) (Nat.cast_nonneg m))]
    exact min_le_right _ _
  have tail : Tendsto (fun m => ∫ x, g x - b m x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Plane ℝ (μ:=μ)]
    apply tendsto_integral_of_dominated_convergence g
    · exact fun m => (gm.sub (bm m)).aestronglyMeasurable
    · exact gi
    · intro m
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      exact sub_le_self _ (le_min (gp x) (Nat.cast_nonneg m))
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with m hm
      simp [b,min_eq_left hm]
  have trunc (m) : Tendsto (fun n => ∫ x, d n x * b m x ∂μ) atTop (𝓝 0) := by
    have hi := (bl m).integrable (by norm_num)
    have h := (ht _ (bl m)).sub_const (∫ x, f x * b m x ∂μ)
    rw [sub_self] at h
    apply h.congr'
    refine Eventually.of_forall fun n => ?_
    simp only [d, sub_mul]
    exact (integral_sub (hi.bdd_mul (hu n).meas.aestronglyMeasurable (Eventually.of_forall (hu n).bd))
      (hi.bdd_mul hf.meas.aestronglyMeasurable (Eventually.of_forall hf.bd))).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := (tail.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [Metric.tendsto_nhds.mp (trunc m) _ (half_pos hε)] with n hn
  apply lt_of_le_of_lt (dist_triangle _ (∫ x, d n x * b m x ∂μ) _)
  refine add_halves ε ▸ ?_
  apply add_lt_add _ hn
  rw [dist_eq_norm_sub,← integral_rnDeriv_smul hac]
  simp only [smul_eq_mul]
  change ‖(∫ x, g x * d n x ∂μ) - _‖ < _
  rw [← integral_sub (gi.mul_bdd (dm n).aestronglyMeasurable (Eventually.of_forall (db n)))
    (((bl m).integrable (by norm_num)).bdd_mul (dm n).aestronglyMeasurable (Eventually.of_forall (db n)))]
  apply lt_of_le_of_lt _ hm
  apply norm_integral_le_of_norm_le (gi.sub ((bl m).integrable (by norm_num)))
  refine Eventually.of_forall fun x => ?_
  rw [mul_comm (g x),← mul_sub,norm_mul,Real.norm_eq_abs (g x - _),
    abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (min_le_left _ _)) (db n x)
