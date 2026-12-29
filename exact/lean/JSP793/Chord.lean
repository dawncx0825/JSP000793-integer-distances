import JSP793.Arc
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

abbrev Pair := ℝ × ℝ
def point (p : Pair) : Plane := !₂[p.1,p.2]
lemma point_null {S : Set Plane} (hs : volume S = 0) : volume (point ⁻¹' S) = 0 :=
  ((PiLp.volume_preserving_toLp (Fin 2)).comp
    (volume_preserving_finTwoArrow ℝ).symm).preimage_null hs

def root (s : ℝ) := Real.sqrt (1 - s^2)
def arc (w : Plane) (s : ℝ) : Plane :=
  !₂[root s * w 0 - s * w 1,root s * w 1 + s * w 0]

lemma arc_cont (w : Plane) : Continuous (arc w) := by
  change Continuous ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm ∘ (fun s => (arc w s).ofLp))
  apply Continuous.comp (by fun_prop)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [arc,root] <;> fun_prop

lemma len_sq (w : Plane) : ‖w‖^2 = w 0 ^ 2 + w 1 ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Real.norm_eq_abs]

lemma root_eq {s : ℝ} (hs : s ∈ seg) : 0 < root s ∧ root s ^ 2 + s^2 = 1 := by
  have h : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  exact ⟨Real.sqrt_pos.mpr h,by unfold root; rw [Real.sq_sqrt h.le]; ring⟩

lemma arc_len (w : Plane) {s : ℝ} (hs : s ∈ seg) : ‖arc w s‖ = ‖w‖ := by
  have h : ‖arc w s‖^2 = ‖w‖^2 := by
    rw [len_sq,len_sq]
    simp only [arc,Matrix.cons_val_zero,Matrix.cons_val_one,WithLp.ofLp_toLp]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * (root_eq hs).2
  nlinarith [norm_nonneg (arc w s),norm_nonneg w]

lemma arc_zero (w : Plane) : arc w 0 = w := by
  ext i
  fin_cases i <;> simp [arc,root]

def X (w x : Plane) (p : Pair) :=
  ((p.1 - x 0)*w 0 + (p.2 - x 1)*w 1) / ‖w‖^2
def Y (w x : Plane) (p : Pair) :=
  ((p.2 - x 1)*w 0 - (p.1 - x 0)*w 1) / ‖w‖^2
def rad (a b : ℝ) := (4 - (a^2+b^2))*b^2/(a^2+b^2)
def solve (a b : ℝ) : Pair :=
  let c := -a * Real.sqrt (rad a b) / b
  ((c-b)/2,(c+b)/2)
def decoder (w x : Plane) (p : Pair) : Pair := solve (X w x p) (Y w x p)

lemma decode_real {s t : ℝ} (hs : s ∈ seg) (ht : t ∈ seg) (hne : s ≠ t) :
    0 < rad (root t - root s) (t-s) ∧ solve (root t - root s) (t-s) = (s,t) := by
  obtain ⟨ha,ea⟩ := root_eq hs
  obtain ⟨hb,eb⟩ := root_eq ht
  have hy := sub_ne_zero.mpr (Ne.symm hne)
  have hp : 0 < (root t-root s)^2+(t-s)^2 := by positivity
  have h1 : (root t-root s)*(root t+root s) = -(t-s)*(t+s) := by
    linear_combination eb - ea
  have h2 : rad (root t-root s) (t-s) = (root t+root s)^2 := by
    unfold rad
    apply (div_eq_iff hp.ne').mpr
    linear_combination - 2*(t-s)^2 * ea - 2*(t-s)^2 * eb -
      ((root t-root s)*(root t+root s) - (t-s)*(t+s)) * h1
  rw [h2]
  refine ⟨by positivity,?_⟩
  unfold solve
  rw [h2,Real.sqrt_sq (by linarith : 0 ≤ root t + root s)]
  have he : -(root t - root s)*(root t + root s)/(t-s) = t+s := by
    apply (div_eq_iff hy).mpr
    linarith
  rw [he]
  ext <;> dsimp <;> ring

lemma decode {w : Plane} (hw : w ≠ 0) (x : Plane) {s t : ℝ}
    (hs : s ∈ seg) (ht : t ∈ seg) (hne : s ≠ t) :
    let z := x - arc w s + arc w t
    let p := (z 0,z 1)
    Y w x p ≠ 0 ∧ 0 < rad (X w x p) (Y w x p) ∧ decoder w x p = (s,t) := by
  let z := x - arc w s + arc w t
  let p := (z 0,z 1)
  have hn : ‖w‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  have hx : X w x p = root t - root s := by
    apply (div_eq_iff hn).mpr
    rw [len_sq]; simp [p,z,arc]; ring
  have hy : Y w x p = t-s := by
    apply (div_eq_iff hn).mpr
    rw [len_sq]; simp [p,z,arc]; ring
  change Y w x p ≠ 0 ∧ 0 < rad (X w x p) (Y w x p) ∧ decoder w x p = (s,t)
  unfold decoder
  rw [hx,hy]
  exact ⟨sub_ne_zero.mpr (Ne.symm hne),decode_real hs ht hne⟩

def Dm (w x : Plane) : Set Pair :=
  {p | Y w x p ≠ 0 ∧ 0 < rad (X w x p) (Y w x p)}

lemma smooth_decoder (w x : Plane) : DifferentiableOn ℝ (decoder w x) (Dm w x) := by
  intro p hp
  have hy : Y w x p ≠ 0 := hp.1
  have hr : rad (X w x p) (Y w x p) ≠ 0 := ne_of_gt hp.2
  have hn : X w x p ^ 2 + Y w x p ^ 2 ≠ 0 := by positivity
  have hx' : DifferentiableAt ℝ (X w x) p := by unfold X; fun_prop
  have hy' : DifferentiableAt ℝ (Y w x) p := by unfold Y; fun_prop
  have h : DifferentiableAt ℝ (fun q => Real.sqrt (rad (X w x q) (Y w x q))) p := by
    refine DifferentiableAt.sqrt (f := fun q => rad (X w x q) (Y w x q)) ?_ hr
    unfold rad; fun_prop (disch := assumption)
  apply DifferentiableAt.differentiableWithinAt
  unfold decoder solve
  fun_prop (disch := assumption)

def chord (v : ℝ → Plane) (x : Plane) (p : Pair) := x - v p.1 + v p.2

lemma chord_ac {w : Plane} (hw : w ≠ 0) (x : Plane) :
    (σ.prod σ).map (chord (arc w) x) ≪ volume := by
  have hv := (arc_cont w).measurable
  have hm : Measurable (chord (arc w) x) := by unfold chord; fun_prop
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hzero
  rw [Measure.map_apply hm hS]
  have H : volume (decoder w x '' (Dm w x ∩ point ⁻¹' S)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((smooth_decoder w x).mono inter_subset_left) (measure_mono_null inter_subset_right (point_null hzero))
  have H' : (σ.prod σ) (decoder w x '' (Dm w x ∩ point ⁻¹' S)) = 0 := by
    rw [show σ.prod σ = (volume : Measure Pair).restrict (seg ×ˢ seg) from
      Measure.prod_restrict _ _]
    exact Measure.absolutelyContinuous_restrict H
  have diag : ∀ᵐ p ∂σ.prod σ, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun p : Pair => p.1 ≠ p.2) (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall fun s => (σ.ae_ne s).mono fun t h => Ne.symm h
  have mem : ∀ᵐ p ∂σ.prod σ, p.1 ∈ seg ∧ p.2 ∈ seg := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun p : Pair => p.1 ∈ seg ∧ p.2 ∈ seg) (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ⟨hs,ht⟩
  apply le_antisymm _ (zero_le _)
  refine (measure_mono_ae ?_).trans H'.le
  filter_upwards [diag,mem] with p hne hp
  intro hpS
  let z := chord (arc w) x p
  obtain ⟨ha,hb,hc⟩ := decode hw x hp.1 hp.2 hne
  have e : point (z 0,z 1) = z := by ext i; fin_cases i <;> rfl
  refine ⟨(z 0,z 1),⟨⟨ha,hb⟩,?_⟩,hc⟩
  exact show point (z 0,z 1) ∈ S from e.symm ▸ (show z ∈ S from hpS)
