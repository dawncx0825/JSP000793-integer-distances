import JSP793.Grid
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace JSP793
open Erdos953Formalization Real

def Dot.vec (u : Dot) : Plane := !₂[u.x, u.y]

lemma vec_clear {δ : ℝ} {u v : Dot} (h : Clear δ u v) :
    AwayFromIntegers δ (dist u.vec v.vec) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simpa [Dot.vec, Fin.sum_univ_two, Real.dist_eq, sq_abs] using h

lemma vec_bound {δ B t : ℝ} {u : Dot} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hB : 1 ≤ B) (h : Box B 1 (1/100000000) δ t u) :
    dist u.vec 0 + 1 < 1000 * B^2 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  have hb : 1 ≤ B^2 := one_le_pow₀ hB
  have hx : 0 ≤ u.x := add_nonneg h0 h2
  have hx' : u.x ≤ 496*B^2 := by unfold Dot.x; linarith
  have hy : u.y ≤ 2*B^2 := by nlinarith [mul_nonneg ht (show 0 ≤ B by linarith)]
  have hsum : dist u.vec 0 ≤ u.x + u.y := by
    rw [EuclideanSpace.dist_eq]
    simp [Dot.vec, Fin.sum_univ_two, sq_abs]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_nonneg hx h4]⟩
  linarith

/-- The factor in the explicit lower bound, with the grid density removed. -/
def coeff : ℝ := (1/100000000) / (9 * sqrt 1000)

lemma coeff_pos : 0 < coeff := by unfold coeff; positivity

lemma scale {R t : ℝ} (hR : 1000 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1/10000) :
    ∃ n : ℕ, 1000 * ((8 + 10000*t)^n)^2 ≤ R ∧
      coeff * sqrt R * exp (-301*t*log R) ≤ (1/100000000) * 8^n := by
  let D := 8 + 10000*t
  have hd : 8 ≤ D := by dsimp [D]; linarith
  have h9 : D ≤ 9 := by dsimp [D]; linarith
  have hd0 : 0 < D := by linarith
  have hr0 : 0 < R := by linarith
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show 1 ≤ R/1000 by linarith)
    (show 1 < D^2 by nlinarith)
  rw [← pow_mul, mul_comm 2, pow_mul] at hn hn'
  rw [pow_succ D n] at hn'
  refine ⟨n, by change 1000 * (D^n)^2 ≤ R; linarith, ?_⟩
  have hlog : 1250 * (n : ℝ) ≤ 301 * log R := by
    have h1 := Real.log_le_log (show 0 < (D^n)^2 by positivity)
      (show (D^n)^2 ≤ R by linarith)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h1
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
      (show (2:ℝ)^3 ≤ D by norm_num; exact hd)
    rw [Real.log_pow, Nat.cast_ofNat] at h2
    have h3 : (1250:ℝ) ≤ 602 * log D := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)]
  have hloss : D^n * exp (-301*t*log R) ≤ (8:ℝ)^n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp, Real.log_pow, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < D/8 by positivity)
    rw [Real.log_div hd0.ne' (by norm_num)] at h1
    have h2 : log D - log 8 ≤ 1250*t := by dsimp [D] at *; linarith
    linarith [mul_le_mul_of_nonneg_right hlog ht,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
  have hrad : sqrt R ≤ 9 * sqrt 1000 * D^n := by
    have h1 := pow_le_pow_left₀ hd0.le h9 2
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [mul_pow] at hn'
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (D^n))]
  have hc : coeff * sqrt R ≤ (1/100000000) * D^n := by
    unfold coeff
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hloss (by norm_num))

theorem packing {R δ : ℝ} (hR : 1000 ≤ R) (hd : 0 < δ) (hs : δ ≤ 1/100000000) :
    ∃ P : Finset Plane, (∀ x ∈ P, dist x 0 + 1 < R) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → AwayFromIntegers δ (dist x y)) ∧
      coeff * sqrt R * exp (-301*sqrt δ*log R) ≤ (P.card : ℝ)*δ^2 := by
  classical
  have ht := Real.sqrt_nonneg δ
  have ht2 := Real.sq_sqrt hd.le
  have ht' : sqrt δ ≤ 1/10000 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  obtain ⟨n,h1,h2⟩ := scale hR ht ht'
  obtain ⟨I,inst,f,h3,h4,h5⟩ := tree n ht ht' ht2 hd (z:=1) (by norm_num)
    le_rfl hs le_rfl (Or.inl (by norm_num))
  let g : I → Plane := fun i => (f i).vec
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h := vec_clear (h5 i j hne) 0
    change δ ≤ |dist (g i) (g j) - ((0:ℤ):ℝ)| at h
    simp [hij] at h
    exact hd.not_ge h
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (vec_bound hd ht (one_le_pow₀ (by linarith)) (h4 i)).trans_le h1
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact vec_clear (h5 i j (fun e => hne (congrArg g e)))
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact h2.trans h3

end JSP793
