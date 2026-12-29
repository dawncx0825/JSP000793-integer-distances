import JSP793.Scale
import JSP793.Extrema

/-! Growth of the two open-disk extremal functions.
The external upper bound is invoked in JSP793.Extrema. -/

noncomputable section
open Real Erdos953Formalization
namespace JSP793

lemma lower_N {R δ : ℝ} (hR : 1000 ≤ R) (hd : 0 < δ) (hs : δ ≤ 1/100000000) :
    coeff * sqrt R * exp (-301*sqrt δ*log R) ≤ N R δ * δ^2 := by
  obtain ⟨P,hb,hsep,hc⟩ := packing hR hd hs
  obtain ⟨C,_,hu⟩ := upper
  have hP : (P.card : ℝ) ∈ Counts R δ :=
    ⟨P,fun x hx => by linarith [hb x hx],hsep,rfl⟩
  have hbdd : BddAbove (Counts R δ) :=
    ⟨_,(hu R (by linarith)).2 δ hd (by linarith)⟩
  exact hc.trans (mul_le_mul_of_nonneg_right (le_csSup hbdd hP) (sq_nonneg δ))

theorem packing_order (A : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R δ : ℝ, 1000 ≤ R →
      0 < δ → δ ≤ 1/100000000 → sqrt δ * log R ≤ A →
      c * (δ^2)⁻¹ * sqrt R ≤ N R δ ∧ N R δ ≤ C * (δ^2)⁻¹ * sqrt R := by
  obtain ⟨C,hC,hu⟩ := upper
  refine ⟨coeff * exp (-301*A),C,mul_pos coeff_pos (exp_pos _),hC,?_⟩
  intro R δ hR hd hs hA
  constructor
  · have h1 := Real.exp_le_exp.mpr
      (show -301*A ≤ -301*sqrt δ*log R by linarith)
    have h2 := (mul_le_mul_of_nonneg_left h1
      (mul_nonneg coeff_pos.le (Real.sqrt_nonneg R))).trans (lower_N hR hd hs)
    rw [mul_right_comm _ ((δ^2)⁻¹), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  · apply csSup_le _ ((hu R (by linarith)).2 δ hd (by linarith))
    exact ⟨0,∅,by simp,by simp,by simp⟩

lemma choose_delta {R : ℝ} (hR : 1000 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100000000 ∧ sqrt δ * log R ≤ 1 := by
  have hl := Real.log_pos (show 1 < R by linarith)
  let t := 1/(10000 + log R)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/10000 := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨t^2,by positivity,by nlinarith,?_⟩
  rw [Real.sqrt_sq ht.le]
  unfold t
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem area_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 1000 ≤ R →
      c * sqrt R ≤ JSP793.M R ∧ JSP793.M R ≤ C * sqrt R := by
  obtain ⟨C,hC,hu⟩ := upper
  have ht := coeff_pos
  refine ⟨π / 16 * coeff * exp (-301), π*C, by positivity, by positivity, ?_⟩
  intro R hR
  have ha := (hu R (by linarith)).1
  obtain ⟨δ,hd,hs,hl⟩ := choose_delta hR
  obtain ⟨P,hb,hsep,hc⟩ := packing hR hd hs
  have hm := thicken hd hs P hb hsep
  refine ⟨le_trans ?_ (le_csSup ⟨_,ha⟩ hm), csSup_le ⟨_,hm⟩ ha⟩
  have h1 := Real.exp_le_exp.mpr (show -301 ≤ -301*sqrt δ*log R by linarith)
  have h2 := (mul_le_mul_of_nonneg_left h1
    (mul_nonneg ht.le (Real.sqrt_nonneg R))).trans hc
  linarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]

end JSP793

namespace JSP793

/-- The supremum of cardinalities is realized by a finite packing. -/
theorem packing_max {R δ : ℝ} (hR : 1 ≤ R) (hd : 0 < δ) (hs : δ < 1/10) :
    IsGreatest (Counts R δ) (N R δ) := by
  obtain ⟨C,hC,hu⟩ := upper
  let S : Set ℕ := {k | (k : ℝ) ∈ Counts R δ}
  have h0 : S.Nonempty := by
    refine ⟨0,?_⟩
    change ((0:ℕ) : ℝ) ∈ Counts R δ
    exact ⟨∅,by simp,by simp,by simp⟩
  have hbd : BddAbove S := by
    obtain ⟨k,hk⟩ := exists_nat_gt (C * (δ^2)⁻¹ * sqrt R)
    refine ⟨k,?_⟩
    intro n hn
    exact Nat.cast_le (α:=ℝ) |>.mp (((hu R hR).2 δ hd hs _ hn).trans hk.le)
  obtain ⟨m,hm⟩ := hbd.exists_isGreatest_of_nonempty h0
  have hmax : IsGreatest (Counts R δ) (m:ℝ) := by
    refine ⟨hm.1,?_⟩
    rintro _ ⟨P,hb,hsep,rfl⟩
    exact Nat.cast_le.mpr (hm.2 (show P.card ∈ S from ⟨P,hb,hsep,rfl⟩))
  unfold N
  rwa [hmax.csSup_eq]

/-- Uniform on the entire range in Theorem 1, without a separate smallness hypothesis. -/
theorem uniform_order (A : ℝ) (hA : 0 < A) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R₀ ∧ ∀ R δ : ℝ, R₀ ≤ R →
      0 < δ → sqrt δ * log R ≤ A →
      c * (δ^2)⁻¹ * sqrt R ≤ N R δ ∧ N R δ ≤ C * (δ^2)⁻¹ * sqrt R := by
  obtain ⟨c,C,hc,hC,h⟩ := packing_order A
  refine ⟨c,C,max 1000 (exp (10000*A)),hc,hC,le_max_of_le_left (by norm_num),?_⟩
  intro R δ hr hd ha
  obtain ⟨h1,h2⟩ := max_le_iff.mp hr
  apply h R δ h1 hd _ ha
  have hl := Real.log_le_log (exp_pos _) h2
  rw [Real.log_exp] at hl
  have h3 : sqrt δ ≤ 1/10000 := by
    apply le_of_mul_le_mul_right _ hA
    linarith [mul_le_mul_of_nonneg_left hl (sqrt_nonneg δ)]
  nlinarith [Real.sq_sqrt hd.le, Real.sqrt_nonneg δ]

end JSP793
