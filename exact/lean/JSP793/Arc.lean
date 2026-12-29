import JSP793.Tests
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

abbrev seg : Set ℝ := Ioo (-1) 1
abbrev σ : Measure ℝ := volume.restrict seg
instance segFinite : IsFiniteMeasure σ := by
  exact ⟨by simp [σ,seg,Real.volume_Ioo]⟩

def avg (v : ℝ → Plane) (d : Fn) (x : Plane) : ℝ := ∫ s, d (x + v s) ∂σ
def twice (v : ℝ → Plane) (d : Fn) (x : Plane) : ℝ := ∫ s, avg v d (x - v s) ∂σ

variable {v : ℝ → Plane} {d : Fn}

lemma avg_m (hv : Measurable v) (hd : Measurable d) : Measurable (avg v d) :=
  (show StronglyMeasurable (fun p : Plane × ℝ => d (p.1 + v p.2)) from
    (hd.comp (measurable_fst.add (hv.comp measurable_snd))).stronglyMeasurable).integral_prod_right' |>.measurable

lemma twice_m (hv : Measurable v) (hd : Measurable d) : Measurable (twice v d) := by
  have hm := avg_m hv hd
  exact (show StronglyMeasurable (fun p : Plane × ℝ => avg v d (p.1 - v p.2)) from
    (hm.comp (measurable_fst.sub (hv.comp measurable_snd))).stronglyMeasurable).integral_prod_right' |>.measurable

lemma avg_b {C : ℝ} (hb : ∀ x, ‖d x‖ ≤ C) (v : ℝ → Plane) (x : Plane) :
    ‖avg v d x‖ ≤ 2*C := by
  have h := norm_integral_le_of_norm_le (μ:=σ) (f:=fun s => d (x + v s))
    (integrable_const C) (Eventually.of_forall fun s => hb _)
  norm_num [avg,integral_const,Measure.real,σ,seg,Real.volume_Ioo,smul_eq_mul] at h ⊢; exact h

lemma twice_b (hb : ∀ x, ‖d x‖ ≤ 1) (v : ℝ → Plane) (x : Plane) :
    ‖twice v d x‖ ≤ 4 := by
  have h := norm_integral_le_of_norm_le (μ:=σ) (f:=fun s => avg v d (x - v s))
    (integrable_const (2*1:ℝ)) (Eventually.of_forall fun s => avg_b hb v _)
  unfold twice
  refine h.trans ?_
  norm_num [integral_const,Measure.real,σ,seg,Real.volume_Ioo]

lemma avg_int (hv : Measurable v) (hd : Measurable d) (hi : Integrable d) :
    Integrable (fun p : Plane × ℝ => d (p.1 + v p.2)) (volume.prod σ) := by
  refine (integrable_prod_iff' (hd.comp (measurable_fst.add (hv.comp measurable_snd))).aestronglyMeasurable).mpr ⟨Eventually.of_forall fun s =>
    hi.comp_add_right (v s), ?_⟩
  convert integrable_const (μ:=σ) (∫ x, ‖d x‖) using 1
  exact funext fun s => integral_add_right_eq_self (fun x => ‖d x‖) (v s)

lemma square_avg (hv : Measurable v) (hd : Measurable d) (hi : Integrable d)
    (hb : ∀ x, ‖d x‖ ≤ 1) :
    (∫ x, avg v d x * avg v d x) = ∫ x, d x * twice v d x := by
  have hm := avg_m hv hd
  have h1 : Integrable (fun p : Plane × ℝ => avg v d p.1 * d (p.1 + v p.2)) (volume.prod σ) :=
    (avg_int hv hd hi).bdd_mul (hm.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun _ => avg_b hb v _)
  have h2 : Integrable (fun p : Plane × ℝ => d p.1 * avg v d (p.1 - v p.2)) (volume.prod σ) :=
    (hi.comp_fst σ).mul_bdd (hm.comp (measurable_fst.sub (hv.comp measurable_snd))).aestronglyMeasurable (Eventually.of_forall fun _ => avg_b hb v _)
  calc
    _ = ∫ x, ∫ s, avg v d x * d (x + v s) ∂σ := by simp_rw [integral_const_mul]; rfl
    _ = ∫ s, ∫ x, avg v d x * d (x + v s) ∂volume ∂σ := integral_integral_swap h1
    _ = ∫ s, ∫ x, d x * avg v d (x - v s) ∂volume ∂σ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun s => ?_
      dsimp only
      rw [← integral_add_right_eq_self (fun x => d x * avg v d (x - v s)) (v s)]
      simp only [add_sub_cancel_right,mul_comm]
    _ = ∫ x, ∫ s, d x * avg v d (x - v s) ∂σ := (integral_integral_swap h2).symm
    _ = _ := by simp_rw [integral_const_mul]; rfl
