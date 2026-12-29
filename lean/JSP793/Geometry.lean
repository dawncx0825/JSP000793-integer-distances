import Erdos953Formalization.Basic
import Mathlib.Tactic

/-! A coordinate certificate for a whole level of the construction.
The integer and fractional parts stay separate until the final embedding. -/
noncomputable section
namespace JSP793
open Erdos953Formalization

structure Dot where
  h : ℤ
  e : ℝ
  y : ℝ

def Dot.x (a : Dot) := (a.h : ℝ) + a.e

def Clear (δ : ℝ) (a b : Dot) : Prop :=
  AwayFromIntegers δ (Real.sqrt ((b.x - a.x)^2 + (b.y - a.y)^2))

lemma Clear.symm {δ : ℝ} {a b : Dot} (h : Clear δ a b) : Clear δ b a := by
  unfold Clear at *
  convert h using 3 <;> ring

lemma gap {δ s : ℝ} (m : ℤ) (lo : (m : ℝ) + δ ≤ s)
    (hi : s ≤ (m : ℝ) + 1 - δ) : AwayFromIntegers δ s := by
  intro n
  rcases le_or_gt n m with h | h
  · have : (n : ℝ) ≤ m := by exact_mod_cast h
    exact le_trans (by linarith : δ ≤ s - n) (le_abs_self _)
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    exact le_trans (by linarith : δ ≤ -(s - n)) (neg_le_abs _)

lemma clearance {δ H e d B : ℝ} (m : ℤ) (hm : (m : ℝ) = H)
    (hδ : 0 < δ) (hsmall : δ ≤ 1/100000000)
    (hB : 1 ≤ B) (hl : 500 * B^2 ≤ H) (hu : H ≤ 32000 * B^2)
    (he : |e| ≤ 1/1000) (hd : |d| ≤ 17 * B)
    (pay : δ ≤ e ∨ 64001 * B^2 * (δ - e) ≤ d^2) :
    AwayFromIntegers δ (Real.sqrt ((H+e)^2 + d^2)) := by
  have hB2 : 1 ≤ B^2 := by nlinarith
  obtain ⟨hel, heu⟩ := abs_le.mp he
  have hh : 500 ≤ H := by linarith
  have hpos : 0 ≤ H + e := by linarith
  apply gap m
  · rw [hm, Real.le_sqrt (by linarith) (by positivity)]
    by_cases h : δ ≤ e
    · nlinarith [sq_nonneg d,
        pow_le_pow_left₀ (show 0 ≤ H + δ by linarith) (show H + δ ≤ H + e by linarith) 2]
    · have hp := pay.resolve_left h
      have h1 : 2*H + e + δ ≤ 64001 * B^2 := by linarith
      linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (le_of_not_ge h))]
  · rw [hm, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have hd2 : d^2 ≤ (17 * B)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg d) hd 2
    have hp : (9/10 : ℝ) ≤ 1 - δ - e := by linarith
    have hq : 900 * B^2 ≤ (1 - δ - e) * (2*H+1-δ+e) := by
      have := mul_le_mul hp (show 1000 * B^2 ≤ 2*H+1-δ+e by linarith)
        (by positivity) (by linarith)
      linarith
    linarith

/-- Bounds for a subtree with vertical scale B, second weight z and width budget p. -/
def Box (B z p δ t : ℝ) (a : Dot) : Prop :=
  0 ≤ (a.h : ℝ) ∧ (a.h : ℝ) ≤ 495 * B^2 ∧
  0 ≤ a.e ∧ a.e ≤ 4*p - δ ∧
  0 ≤ a.y ∧ a.y ≤ (1 - 1200*t + z/2)*B - 1/4

def shift (B z q : ℝ) (i a : ℕ) (u : Dot) : Dot :=
  ⟨↑(i+8*a) * ⌊1000*B^2⌋ + u.h, 4*q*a + u.e, i * ((1+z/2)*B) + u.y⟩

lemma step_box {B z q p δ t : ℝ} {i a : ℕ} {u : Dot}
    (hB : 1 ≤ B) (hz : 0 ≤ z) (ht : 0 ≤ t) (ht' : t ≤ 1/10000)
    (hq : 0 < q) (hi : i < 8) (ha : a < 4) (ha' : q * (a+1 : ℝ) ≤ p)
    (hb : Box B (z/2) q δ t u) :
    Box ((8+10000*t)*B) z p δ t (shift B z q i a u) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hb
  have hi' : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have ha'' : (a : ℝ) ≤ 3 := by exact_mod_cast (show a ≤ 3 by omega)
  have hD : 8 ≤ 8 + 10000*t := by linarith
  have hB' : 0 < B := by linarith
  have hf := Int.floor_le (1000*B^2)
  have hf' : (0 : ℝ) ≤ ⌊1000*B^2⌋ := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity : (0:ℝ) ≤ 1000*B^2)
  unfold Box shift
  push_cast
  refine ⟨by positivity, ?_, by positivity, by linarith, by positivity, ?_⟩
  · have hw := mul_le_mul (show (i : ℝ) + 8*a ≤ 31 by linarith) hf hf' (by norm_num)
    have hh := pow_le_pow_left₀ (show 0 ≤ 8*B by positivity)
      (mul_le_mul_of_nonneg_right hD hB'.le) 2
    linarith
  · have hy := mul_le_mul_of_nonneg_right hi' (show 0 ≤ (1+z/2)*B by positivity)
    have ht2 := mul_le_mul_of_nonneg_right ht' (show 0 ≤ t*B by positivity)
    linarith [show 0 ≤ t*B by positivity, show 0 ≤ z*B by positivity,
      show 0 ≤ z*t*B by positivity]

lemma pay_row {δ t z B e d q : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t) (ht2 : t^2 = δ)
    (hz : 0 ≤ z) (hq : 0 < q) (hδ : 0 < δ) (he : δ - e ≤ 4*q)
    (hd : (1200*t + z/4)*B ≤ d)
    (choice : q ≤ z^2/400000000 ∨ q ≤ 4*δ) :
    64001 * B^2 * (δ - e) ≤ d^2 := by
  have hB' : 0 < B := by linarith
  have hp : 64001 * (δ - e) ≤ (1200*t + z/4)^2 := by
    rcases choice with h|h <;> nlinarith [mul_nonneg ht hz]
  have hs := pow_le_pow_left₀ (by positivity) hd 2
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg B)]

end JSP793
