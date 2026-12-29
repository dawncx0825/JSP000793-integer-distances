import JSP793.Chord
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {R : ℝ} {f : Fn} {u : ℕ → Fn}
abbrev dom (R : ℝ) : Set Plane := ball 0 R
abbrev diskμ (R : ℝ) : Measure Plane := volume.restrict (dom R)
instance diskFinite (R : ℝ) : IsFiniteMeasure (diskμ R) := ⟨by
  rw [diskμ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact measure_ball_lt_top⟩

structure OnDisk (R : ℝ) (f : Fn) : Prop extends UnitFn f where
  off : ∀ x, x ∉ dom R → f x = 0

lemma OnDisk.intV (hf : OnDisk R f) : Integrable f := by
  have he : (dom R).indicator f = f := by
    ext x; by_cases h : x ∈ dom R
    · exact indicator_of_mem h f
    · rw [indicator_of_notMem h, hf.off x h]
  exact he ▸ IntegrableOn.integrable_indicator (s:=dom R) (f:=f) hf.toUnitFn.int measurableSet_ball

def Weak (R : ℝ) (u : ℕ → Fn) (f : Fn) :=
  ∀ g : Fn, MemLp g 2 (diskμ R) → Tendsto (fun n => ∫ x, u n x * g x ∂diskμ R) atTop
      (𝓝 (∫ x, f x * g x ∂diskμ R))

lemma compact_disk (hu : ∀ n, OnDisk R (u n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, OnDisk R f ∧ Weak R (u ∘ φ) f := by
  obtain ⟨φ,hφ,g,hg,ht⟩ := seq_weak u (fun n => (hu n).toUnitFn) (diskμ R)
  refine ⟨φ,hφ,(dom R).indicator g,⟨⟨hg.meas.indicator measurableSet_ball,
    fun x => indicator_nonneg (fun y _ => hg.pos y) x,?_⟩,
    fun x h => indicator_of_notMem h _⟩,?_⟩
  · intro x
    by_cases h : x ∈ dom R
    · rw [indicator_of_mem h]; exact hg.le x
    · rw [indicator_of_notMem h]; exact zero_le_one
  · intro w hw
    have e : (∫ x, (dom R).indicator g x * w x ∂diskμ R) = ∫ x, g x * w x ∂diskμ R := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:Plane)) (ε:=R))]
        with x hx using congrArg (· * w x) (indicator_of_mem hx g)
    rw [e]; exact ht w hw

lemma test_global (hu : ∀ n, OnDisk R (u n)) (hf : OnDisk R f) (ht : Weak R u f)
    (ν : Measure Plane) [IsFiniteMeasure ν] (ha : ν ≪ volume) :
    Tendsto (fun n => ∫ x, (u n x - f x) ∂ν) atTop (𝓝 0) := by
  apply (weak_ac (fun n => (hu n).toUnitFn) hf.toUnitFn ht (ν.restrict (dom R))
    (ha.restrict _)).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← integral_indicator (show MeasurableSet (dom R) from measurableSet_ball)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases h : x ∈ dom R
  · exact indicator_of_mem h _
  · simp only [indicator_of_notMem h,(hu n).off x h,hf.off x h,sub_self]

lemma smooth_limit (hu : ∀ n, OnDisk R (u n)) (hf : OnDisk R f) (ht : Weak R u f)
    {w : Plane} (hw : w ≠ 0) :
    Tendsto (fun n => ∫ x, avg (arc w) (u n - f) x * avg (arc w) (u n - f) x)
      atTop (𝓝 0) := by
  let v := arc w
  have hv : Measurable v := (arc_cont w).measurable
  let d (n : ℕ) : Fn := u n - f
  have dm (n) : Measurable (d n) := (hu n).meas.sub hf.meas
  have db (n x) : ‖d n x‖ ≤ 1 := by
    change ‖u n x - f x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hu n).le x,(hu n).pos x,hf.le x,hf.pos x]
  have lim (x : Plane) : Tendsto (fun n => twice v (d n) x) atTop (𝓝 0) := by
    have hm : Measurable (chord v x) := by exact (measurable_const.sub (hv.comp measurable_fst)).add (hv.comp measurable_snd)
    apply (test_global hu hf ht _ (chord_ac hw x)).congr'
    refine Eventually.of_forall fun n => ?_
    change (∫ y, d n y ∂(σ.prod σ).map (chord v x)) = _
    rw [integral_map hm.aemeasurable (dm n).aestronglyMeasurable]
    have hi : Integrable (fun p => d n (chord v x p)) (σ.prod σ) :=
      (MemLp.of_bound (p:=1) ((dm n).comp hm).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => db n _)).integrable le_rfl
    exact integral_prod _ hi
  have H : Tendsto (fun n => ∫ x, d n x * twice v (d n) x ∂diskμ R) atTop (𝓝 0) := by
    rw [← integral_zero Plane ℝ (μ:=diskμ R)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 4)
      (fun n => ((dm n).mul (twice_m hv (dm n))).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (db n x)).trans (twice_b (db n) v x)
    · refine Eventually.of_forall fun x => ?_
      apply squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (lim x))
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (db n x)
  apply H.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [square_avg hv (dm n) ((hu n).intV.sub hf.intV) (db n),diskμ,
    ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases h : x ∈ dom R
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h]
    simp [d,(hu n).off x h,hf.off x h]
