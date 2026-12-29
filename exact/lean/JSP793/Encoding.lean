import JSP793.Graph

noncomputable section
open MeasureTheory
namespace JSP793.Mesh

/-- The guards admit no false positives. Every point in the half-open square is safe. -/
lemma valid_radius {n m : ℕ} {p : Site} (hn : 0 < n)
    (hp : 2 ≤ m ∧ norm2 p < ((m:ℤ)-2)^2) :
    (n:ℝ) * dist (anchor n p) 0 + 2 < m := by
  have h : (norm2 p : ℝ) < ((m:ℝ)-2)^2 := by exact_mod_cast hp.2
  rw [← rad_scaled hn] at h
  have hm : (2:ℝ) ≤ m := by exact_mod_cast hp.1
  nlinarith [show 0 ≤ (n:ℝ) * dist (anchor n p) 0 by positivity]

lemma valid_gap {n m : ℕ} (hn : 5 ≤ n) {S : Finset Site} (hs : permitted n m S)
    {p q : Site} (hp : p ∈ S) (hq : q ∈ S) {k : ℕ} (hk : 0 < k) :
    4 < |(n:ℝ) * dist (anchor n p) (anchor n q) - n * (k:ℝ)| := by
  have hn0 : 0 < n := by omega
  have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hnk : (5:ℝ) ≤ (n:ℝ)*k := by nlinarith
  have hpos : 0 ≤ (n:ℝ) * dist (anchor n p) (anchor n q) := by positivity
  by_cases h : k < 2*m+1
  · rcases hs.2 p hp q hq k (Finset.mem_range.mpr h) hk with h1|h1
    · have h2 : (norm2 (p-q) : ℝ) < ((n:ℝ)*k-4)^2 := by exact_mod_cast h1
      rw [← dist_scaled hn0] at h2
      apply lt_of_lt_of_le _ (neg_le_abs _)
      nlinarith
    · have h2 : ((n:ℝ)*k+4)^2 < (norm2 (p-q) : ℝ) := by exact_mod_cast h1
      rw [← dist_scaled hn0] at h2
      apply lt_of_lt_of_le _ (le_abs_self _)
      nlinarith
  · have h1 : (2:ℝ)*m+1 ≤ k := by exact_mod_cast le_of_not_gt h
    have h2 := valid_radius hn0 (hs.1 _ hp)
    have h3 := valid_radius hn0 (hs.1 _ hq)
    have h4 := mul_le_mul_of_nonneg_left (dist_triangle_right (anchor n p) (anchor n q) 0)
      (Nat.cast_nonneg (α:=ℝ) n)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    nlinarith

lemma change_dist {n : ℕ} (hn : 0 < n) {p q : Site} {x y : Plane}
    (hp : x ∈ cell n p) (hq : y ∈ cell n q) :
    |(n:ℝ)*dist (anchor n p) (anchor n q) - n*dist x y| ≤ 4 := by
  have h1 := near hn hp
  have h2 := near hn hq
  have hn' : (0:ℝ) < n := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hn', mul_comm, ← le_div_iff₀ hn', abs_le]
  constructor <;> linarith [show (4:ℝ)/n = 2/n + 2/n by ring,dist_triangle4 (anchor n p) x y (anchor n q),
    dist_triangle4 x (anchor n p) (anchor n q) y, dist_comm x (anchor n p), dist_comm y (anchor n q)]

def value (R : ℝ) (n : ℕ) : ℝ := (alpha n ⌊(n:ℝ)*R⌋₊ : ℝ)/(n:ℝ)^2

theorem safe_region {n : ℕ} (hn : 5 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset Site, MeasurableSet (region n S) ∧ region n S ⊆ Metric.ball 0 R ∧
      Avoids (region n S) ∧ area (region n S) = value R n := by
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  let m := ⌊(n:ℝ)*R⌋₊
  obtain ⟨S,_,hs,hc⟩ := winner n m
  refine ⟨S,region_meas _ _,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp hx
    have h1 := valid_radius hn0 (hs.1 p hp)
    have h2 : (m:ℝ) ≤ n*R := Nat.floor_le (by positivity)
    have h3 := (le_div_iff₀ hn').mp (near hn0 hx)
    apply Metric.mem_ball.mpr
    apply lt_of_mul_lt_mul_left _ hn'.le
    linarith [mul_le_mul_of_nonneg_left (dist_triangle x (anchor n p) 0) hn'.le]
  · intro x hx y hy _ k hk he
    obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨q,hq,hy⟩ := Set.mem_iUnion₂.mp hy
    have h := change_dist hn0 hx hy
    rw [he] at h
    exact (valid_gap hn hs hp hq hk).not_ge h
  · rw [region_area hn0,hc]
    rfl

theorem safe {n : ℕ} (hn : 5 ≤ n) {R : ℝ} (hR : 0 ≤ R) : value R n ∈ Areas R := by
  obtain ⟨S,hm,hb,ha,he⟩ := safe_region hn hR
  exact ⟨region n S,hm,hb,ha,he⟩

lemma site_bound {n m : ℕ} (hn : 0 < n) {p : Site}
    (h : (n:ℝ)*dist (anchor n p) 0 + 2 < m) :
    p ∈ square m ∧ 2 ≤ m ∧ norm2 p < ((m:ℤ)-2)^2 := by
  have h0 : 0 ≤ (n:ℝ)*dist (anchor n p) 0 := by positivity
  have hm : (2:ℝ) ≤ m := by linarith
  have h1 : (norm2 p:ℝ) < ((m:ℝ)-2)^2 := by rw [← rad_scaled hn]; nlinarith
  have h2 : norm2 p < ((m:ℤ)-2)^2 := by exact_mod_cast h1
  refine ⟨?_,by exact_mod_cast hm,h2⟩
  have hm' : (2:ℤ) ≤ m := by exact_mod_cast hm
  unfold norm2 at h2
  simp only [square,Finset.mem_product,Finset.mem_Icc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2]

lemma pair_guard {n k : ℕ} (hn : 0 < n) {p q : Site}
    (h : 4 < |(n:ℝ)*dist (anchor n p) (anchor n q) - n*(k:ℝ)|) :
    norm2 (p-q) < ((n:ℤ)*k-4)^2 ∨ ((n:ℤ)*k+4)^2 < norm2 (p-q) := by
  have h0 : 0 ≤ (n:ℝ)*dist (anchor n p) (anchor n q) := by positivity
  have h1 : 0 ≤ (n:ℝ)*k := by positivity
  rcases lt_abs.mp h with h2|h2
  · right
    have h3 : ((n:ℝ)*k+4)^2 < (norm2 (p-q):ℝ) := by rw [← dist_scaled hn]; nlinarith
    exact_mod_cast h3
  · left
    have h3 : (norm2 (p-q):ℝ) < ((n:ℝ)*k-4)^2 := by rw [← dist_scaled hn]; nlinarith
    exact_mod_cast h3

end JSP793.Mesh
