import JSP793.Geometry

noncomputable section
namespace JSP793
open Erdos953Formalization
set_option maxHeartbeats 2500000

lemma cross {B z q δ t : ℝ} {i a j b : ℕ} {u v : Dot}
    (hB : 1 ≤ B) (hz : 0 ≤ z) (hz' : z ≤ 1) (ht : 0 ≤ t) (ht2 : t^2 = δ)
    (hδ : 0 < δ) (hs : δ ≤ 1/100000000) (hq : 0 < q) (hsq : q ≤ 1/100000000)
    (hi : i < 8) (hj : j < 8) (hb : b < 4) (hlt : i+8*a < j+8*b)
    (hu : Box B (z/2) q δ t u) (hv : Box B (z/2) q δ t v)
    (choice : q ≤ z^2/400000000 ∨ q ≤ 4*δ) :
    Clear δ (shift B z q i a u) (shift B z q j b v) := by
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := hu
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := hv
  have hBp : 0 < B := by linarith
  have hB2 : 1 ≤ B^2 := one_le_pow₀ hB
  have hi' : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast (show j ≤ 7 by omega)
  have ha' : (a : ℝ) ≤ 3 := by exact_mod_cast (show a ≤ 3 by omega)
  have hb' : (b : ℝ) ≤ 3 := by exact_mod_cast (show b ≤ 3 by omega)
  let x := shift B z q i a u
  let y := shift B z q j b v
  have hh : 500*B^2 ≤ (y.h : ℝ) - x.h ∧ (y.h : ℝ) - x.h ≤ 32000*B^2 := by
    have hf := Int.floor_le (1000*B^2)
    have hf' := Int.lt_floor_add_one (1000*B^2)
    have hfp : (0 : ℝ) ≤ ⌊1000*B^2⌋ := by linarith
    have hg : (i : ℝ) + 8*a + 1 ≤ j + 8*(b : ℝ) := by
      exact_mod_cast (show i + 8*a + 1 ≤ j + 8*b by omega)
    dsimp [x,y,shift]
    push_cast
    constructor
    · linarith [mul_le_mul_of_nonneg_right hg hfp]
    · linarith [mul_le_mul_of_nonneg_right (show (j : ℝ) + 8*b ≤ 31 by linarith) hfp,
        show 0 ≤ ((i : ℝ)+8*a)*↑⌊1000*B^2⌋ by positivity]
  have he : |y.e - x.e| ≤ 1/1000 := by
    dsimp [x,y,shift]
    have h1 := mul_le_mul_of_nonneg_left ha' hq.le
    have h2 := mul_le_mul_of_nonneg_left hb' hq.le
    have h3 : 0 ≤ q * a := by positivity
    have h4 : 0 ≤ q * b := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  have hd : |y.y - x.y| ≤ 17*B := by
    dsimp [x,y,shift]
    have h1 := mul_le_mul_of_nonneg_right hi' (show 0 ≤ (1+z/2)*B by positivity)
    have h2 := mul_le_mul_of_nonneg_right hj' (show 0 ≤ (1+z/2)*B by positivity)
    have h3 : 0 ≤ (i : ℝ)*((1+z/2)*B) := by positivity
    have h4 : 0 ≤ (j : ℝ)*((1+z/2)*B) := by positivity
    have h5 := mul_le_mul_of_nonneg_right hz' hBp.le
    have h6 : 0 ≤ t * B := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  change Clear δ x y
  unfold Clear Dot.x
  rw [show (y.h : ℝ) + y.e - (x.h + x.e) = ((y.h : ℝ)-x.h) + (y.e-x.e) by ring]
  apply clearance (y.h-x.h) (by push_cast; rfl) hδ hs hB hh.1 hh.2 he hd
  rcases lt_or_eq_of_le (show a ≤ b by omega) with h|h
  · left
    have hab : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    dsimp [x,y,shift]
    linarith [mul_le_mul_of_nonneg_left hab hq.le]
  · right
    apply pay_row hB ht ht2 hz hq hδ _ _ choice
    · dsimp [x,y,shift]
      rw [h]
      linarith
    · have hij : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      dsimp [x,y,shift]
      linarith [mul_le_mul_of_nonneg_right hij (show 0 ≤ (1+z/2)*B by positivity),
        show 0 ≤ t*B by positivity]

lemma same {B z q δ : ℝ} {i a : ℕ} {u v : Dot} (h : Clear δ u v) :
    Clear δ (shift B z q i a u) (shift B z q i a v) := by
  unfold Clear Dot.x at *
  dsimp [shift]
  push_cast
  convert h using 3 <;> ring

/-- A finite indexed family. The clearance condition itself implies injectivity. -/
def Family (n : ℕ) (B z p δ t : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Dot),
    p * 8^n ≤ (Fintype.card I : ℝ)*δ^2 ∧
    (∀ k, Box B z p δ t (f k)) ∧
    ∀ k l, k ≠ l → Clear δ (f k) (f l)

lemma join {n m : ℕ} {B z p q δ t : ℝ}
    (hB : 1 ≤ B) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/10000) (ht2 : t^2 = δ)
    (hδ : 0 < δ) (hs : δ ≤ 1/100000000) (hq : 0 < q) (hsq : q ≤ 1/100000000)
    (hm : m ≤ 4) (hp : p = q*m)
    (choice : q ≤ z^2/400000000 ∨ q ≤ 4*δ)
    (child : Family n B (z/2) q δ t) :
    Family (n+1) ((8+10000*t)*B) z p δ t := by
  obtain ⟨I, inst, f, count, box, sep⟩ := child
  let g : Fin 8 × Fin m × I → Dot :=
    fun k => shift B z q k.1.val k.2.1.val (f k.2.2)
  refine ⟨_, inferInstance, g, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, hp, pow_succ]
    linarith [mul_le_mul_of_nonneg_left count (Nat.cast_nonneg (α := ℝ) m)]
  · rintro ⟨i,a,k⟩
    apply step_box hB hz ht ht' hq i.isLt (lt_of_lt_of_le a.isLt hm) _ (box k)
    rw [hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast a.isLt) hq.le
  · rintro ⟨i,a,k⟩ ⟨j,b,l⟩ hne
    rcases lt_trichotomy (i.val+8*a.val) (j.val+8*b.val) with h|h|h
    · exact cross hB hz hz' ht ht2 hδ hs hq hsq i.isLt j.isLt
        (lt_of_lt_of_le b.isLt hm) h (box k) (box l) choice
    · have hij : i = j := Fin.ext (by omega)
      have hab : a = b := Fin.ext (by omega)
      subst j b
      exact same (sep k l (fun e => hne (by rw [e])))
    · exact (cross hB hz hz' ht ht2 hδ hs hq hsq j.isLt i.isLt
        (lt_of_lt_of_le a.isLt hm) h (box l) (box k) choice).symm

end JSP793
