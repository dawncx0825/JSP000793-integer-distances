import JSP793.Tree

noncomputable section
namespace JSP793
open Erdos953Formalization

def slots (s δ : ℝ) := ⌊s/δ⌋₊ + 1

lemma slots_bound {s δ : ℝ} (hs : 0 ≤ s) (hd : 0 < δ) (i : Fin (slots s δ)) :
    (i.val : ℝ)*δ ≤ s := by
  have h : i.val ≤ ⌊s/δ⌋₊ := Nat.le_of_lt_succ i.isLt
  exact (le_div_iff₀ hd).mp ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))

lemma slots_count {s δ : ℝ} (hd : 0 < δ) : s ≤ (slots s δ : ℝ)*δ := by
  rw [← div_le_iff₀ hd]
  simpa [slots] using (Nat.lt_floor_add_one (s/δ)).le

lemma grid_diff {δ : ℝ} (hd : 0 < δ) {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    δ^2 ≤ ((j.val : ℝ)*δ - i.val*δ)^2 := by
  rcases lt_or_gt_of_ne h with h|h
  · have h1 : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    exact pow_le_pow_left₀ hd.le (by linarith [mul_le_mul_of_nonneg_right h1 hd.le]) 2
  · have h1 : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    rw [← neg_sub (i.val * δ : ℝ) (j.val * δ : ℝ), neg_sq]
    exact pow_le_pow_left₀ hd.le (by linarith [mul_le_mul_of_nonneg_right h1 hd.le]) 2

lemma leaf {p z δ t : ℝ} (hz : 0 ≤ z) (ht' : t ≤ 1/10000)
    (hd : 0 < δ) (hp : δ ≤ p) (hs : p ≤ 1/100000000) :
    Family 0 1 z p δ t := by
  have hp0 := hd.trans_le hp
  let f : Fin (slots (2*p) δ) × Fin (slots (1/2) δ) → Dot :=
    fun k => ⟨0,k.1.val*δ,k.2.val*δ⟩
  refine ⟨_, inferInstance, f, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_zero]
    have hc := mul_le_mul (slots_count (s := 2*p) hd) (slots_count (s := 1/2) hd)
      (by norm_num) (by positivity)
    linarith
  · rintro ⟨i,j⟩
    have hx := slots_bound (by positivity) hd i
    have hy := slots_bound (by norm_num) hd j
    simp only [Box, f, Int.cast_zero]
    exact ⟨le_rfl, by norm_num, by positivity, by linarith, by positivity, by linarith⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    unfold Clear Dot.x
    simp only [f, Int.cast_zero, zero_add]
    apply gap 0
    · rw [Int.cast_zero, zero_add]
      apply Real.le_sqrt_of_sq_le
      by_cases he : i = k
      · have hj : j ≠ l := fun hh => h (by rw [he,hh])
        exact (grid_diff hd hj).trans (le_add_of_nonneg_left (sq_nonneg _))
      · exact (grid_diff hd he).trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [Int.cast_zero, Real.sqrt_le_iff]
      have h1 := slots_bound (by positivity) hd i
      have h2 := slots_bound (by positivity) hd k
      have h3 := slots_bound (by norm_num) hd j
      have h4 := slots_bound (by norm_num) hd l
      have hx : |(k.val : ℝ)*δ - i.val*δ| ≤ 1/10 := by
        rw [abs_le]
        constructor <;> linarith [show 0 ≤ (i.val : ℝ)*δ by positivity,
          show 0 ≤ (k.val : ℝ)*δ by positivity]
      have hy : |(l.val : ℝ)*δ - j.val*δ| ≤ 1/2 := by
        rw [abs_le]
        constructor <;> linarith [show 0 ≤ (j.val : ℝ)*δ by positivity,
          show 0 ≤ (l.val : ℝ)*δ by positivity]
      have h5 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have h6 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs] at h5 h6
      exact ⟨by linarith, by nlinarith⟩

/-- The four-way split stops once a further split would make the grid too narrow. -/
theorem tree (n : ℕ) {z p δ t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10000)
    (ht2 : t^2 = δ) (hd : 0 < δ)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : δ ≤ p) (hs : p ≤ 1/100000000)
    (inv : p ≤ z^2/100000000 ∨ p < 4*δ) :
    Family n ((8+10000*t)^n) z p δ t := by
  induction n generalizing z p with
  | zero => simpa using leaf hz ht' hd hp hs
  | succ n ih =>
    rw [pow_succ']
    have hB : 1 ≤ (8+10000*t)^n := one_le_pow₀ (by linarith)
    by_cases h : 4*δ ≤ p
    · have h1 := inv.resolve_right (not_lt.mpr h)
      refine join (m:=4) hB hz hz' ht ht' ht2 hd (hp.trans hs)
        (q:=p/4) (by linarith) (by linarith) (by decide) (by norm_num)
        (Or.inl (by linarith)) ?_
      apply ih (by positivity) (by linarith) (by linarith) (by linarith)
      left
      linarith
    · refine join (m:=1) hB hz hz' ht ht' ht2 hd (hp.trans hs)
        (q:=p) (hd.trans_le hp) hs (by decide) (by simp)
        (Or.inr (by linarith)) ?_
      exact ih (by positivity) (by linarith) hp hs (Or.inr (by linarith))

end JSP793
