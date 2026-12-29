import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import JSP793.AnyDisk
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1000000

abbrev Fn := Plane → ℝ
structure UnitFn (f : Fn) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

lemma UnitFn.bd {f : Fn} (h : UnitFn f) (x : Plane) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (h.pos x)]; exact h.le x

variable {μ : Measure Plane} [IsFiniteMeasure μ]
lemma UnitFn.lp {f : Fn} (h : UnitFn f) : MemLp f 2 μ :=
  MemLp.of_bound h.meas.aestronglyMeasurable 1 (Eventually.of_forall h.bd)

lemma UnitFn.int {f : Fn} (h : UnitFn f) : Integrable f μ :=
  h.lp.integrable (by norm_num)

lemma seq_weak (u : ℕ → Fn) (hu : ∀ n, UnitFn (u n)) (μ : Measure Plane)
    [IsFiniteMeasure μ] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Fn, UnitFn f ∧
    ∀ g : Fn, MemLp g 2 μ → Tendsto (fun n => ∫ x, u (φ n) x * g x ∂μ) atTop
      (𝓝 (∫ x, f x * g x ∂μ)) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let U (n : ℕ) : Lp ℝ 2 μ := ((hu n).lp (μ:=μ)).toLp _
  let d := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
  let T (n : ℕ) := StrongDual.toWeakDual (d (U n))
  let r := (measureUnivNNReal μ : ℝ) ^ (2:ℝ≥0∞).toReal⁻¹ * 1
  have hb (n : ℕ) : T n ∈ WeakDual.toStrongDual ⁻¹' closedBall 0 r := by
    change dist (d (U n)) 0 ≤ r
    rw [dist_zero_right,d.norm_map]
    apply Lp.norm_le_of_ae_bound (by norm_num : (0:ℝ) ≤ 1)
    filter_upwards [((hu n).lp (μ:=μ)).coeFn_toLp] with x hx
    change ‖(((hu n).lp (μ:=μ)).toLp _) x‖ ≤ 1
    rw [hx]; exact (hu n).bd x
  obtain ⟨l,_,φ,hφ,hl⟩ := (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 r).subseq_of_frequently_in (x:=T) (Eventually.of_forall hb).frequently
  let F := d.symm l.toStrongDual
  have ht (g : Fn) (hg : MemLp g 2 μ) :
      Tendsto (fun n => ∫ x, u (φ n) x * g x ∂μ) atTop (𝓝 (∫ x, F x * g x ∂μ)) := by
    let G := hg.toLp g
    have H : Tendsto (fun n => ⟪U (φ n),G⟫) atTop (𝓝 ⟪F,G⟫) := by
      simp only [F,d,InnerProductSpace.toDual_symm_apply]
      exact ((WeakDual.eval_continuous G).tendsto l).comp hl
    have he (v : Lp ℝ 2 μ) (w : Fn) (hw : ⇑v =ᵐ[μ] w) :
        ⟪v,G⟫ = ∫ x, w x * g x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hw, hg.coeFn_toLp] with x hx hy
      change ⟪v x,hg.toLp g x⟫ = _
      rw [hx,hy]; exact mul_comm _ _
    rw [he F F EventuallyEq.rfl] at H
    exact H.congr' (Eventually.of_forall fun n => he _ _ ((hu (φ n)).lp.coeFn_toLp))
  have hs (s : Set Plane) (hm : MeasurableSet s) :
      Tendsto (fun n => ∫ x in s, u (φ n) x ∂μ) atTop (𝓝 (∫ x in s, F x ∂μ)) := by
    have h := ht _ ((memLp_const (1:ℝ)).indicator hm)
    simpa only [← Set.indicator_mul_right, mul_one,integral_indicator hm] using h
  have hi := (Lp.memLp F).integrable (by norm_num)
  have hp : 0 ≤ᵐ[μ] ⇑F := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hi
    exact fun s hm _ => ge_of_tendsto (hs s hm) (Eventually.of_forall fun n =>
      integral_nonneg (hu (φ n)).pos)
  have hb' : ⇑F ≤ᵐ[μ] (fun _ => (1:ℝ)) := by
    apply ae_le_of_forall_setIntegral_le hi (integrable_const _)
    exact fun s hm _ => le_of_tendsto (hs s hm) (Eventually.of_forall fun n =>
      integral_mono (hu (φ n)).int (integrable_const _) (hu (φ n)).le)
  refine ⟨φ,hφ,fun x => max 0 (min 1 (F x)), ⟨measurable_const.max (measurable_const.min (Lp.stronglyMeasurable F).measurable),fun _ => le_max_left _ _,
    fun _ => max_le zero_le_one (min_le_left _ _)⟩,fun g hg => ?_⟩
  have he : (∫ x, max 0 (min 1 (F x)) * g x ∂μ) = ∫ x, F x * g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hp,hb'] with x hx hy
    change 0 ≤ F x at hx
    rw [min_eq_right hy,max_eq_right hx]
  rw [he]; exact ht g hg
