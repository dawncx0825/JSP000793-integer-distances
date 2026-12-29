import JSP793.Limit

/-! Integer evaluation and simultaneous refinement of every retained square. -/
namespace JSP793.Mesh
set_option maxHeartbeats 1200000

def base (m : ℕ) := 2 ^ (square m).card + 1

def total (n m : ℕ) : ℕ := ∑ S ∈ candidates n m, base m ^ S.card

def digit (n m : ℕ) : ℕ := Nat.log (base m) (total n m)

lemma digit_eq (n m : ℕ) : digit n m = alpha n m := by
  obtain ⟨S,hs,hp,hc⟩ := winner n m
  have mem : S ∈ candidates n m :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hp⟩
  have hb : 0 < base m := Nat.succ_pos _
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← hc]
    exact Finset.single_le_sum (f:=fun T => base m ^ T.card) (fun _ _ => Nat.zero_le _) mem
  · have hcount : (candidates n m).card < base m := by
      unfold base
      rw [← Finset.card_powerset]
      exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    refine (Finset.sum_le_card_nsmul (candidates n m) (fun T => base m ^ T.card)
      (base m ^ alpha n m) (fun _ h => Nat.pow_le_pow_right hb (Finset.le_sup (f:=Finset.card) h))).trans_lt ?_
    rw [smul_eq_mul,pow_succ,mul_comm (base m ^ alpha n m)]
    exact Nat.mul_lt_mul_of_pos_right hcount (by positivity)

lemma alpha_mono {n m l : ℕ} (hn : 5 ≤ n) (hl : m ≤ l) : alpha n m ≤ alpha n l := by
  obtain ⟨S,hs,hp,hc⟩ := winner n m
  have hn0 : 0 < n := by omega
  have h (p) (hm : p ∈ S) := site_bound (m:=l) hn0
    ((valid_radius hn0 (hp.1 _ hm)).trans_le (Nat.cast_le.mpr hl))
  rw [← hc]
  refine Finset.le_sup (f:=Finset.card) (s:=candidates n l) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun p h' => (h p h').1),
    fun p h' => (h p h').2,fun _ hx _ hy _ _ hk => pair_guard hn0 (valid_gap hn hp hx hy hk)⟩

abbrev Bits := Fin 2 × Fin 2
def child (p : Site) (b : Bits) : Site := (2*p.1 + b.1.val, 2*p.2 + b.2.val)
lemma child_injective : Function.Injective (fun z : Site × Bits => child z.1 z.2) := by
  rintro ⟨⟨x,y⟩,⟨i,j⟩⟩ ⟨⟨x',y'⟩,⟨i',j'⟩⟩ h
  simp only [child,Prod.mk.injEq] at *
  omega

lemma child_dist {n : ℕ} (hn : 0 < n) (p : Site) (b : Bits) :
    (2*(n:ℝ))*dist (anchor (2*n) (child p b)) (anchor n p) ≤ 2 := by
  let z : Site := (2*p.1,2*p.2)
  have he : anchor n p = anchor (2*n) z := by
    ext i
    fin_cases i <;> simp [anchor,z] <;> ring
  rw [he]
  have h := dist_scaled (show 0 < 2*n by omega) (child p b) z
  push_cast at h
  have h' : norm2 (child p b - z) ≤ 4 := by
    obtain ⟨i,j⟩ := b
    fin_cases i <;> fin_cases j <;> norm_num [norm2,child,z]
  have h'' : (norm2 (child p b - z) : ℝ) ≤ 4 := by exact_mod_cast h'
  nlinarith

lemma double {n m : ℕ} (hn : 5 ≤ n) :
    4 * alpha n m ≤ alpha (2*n) (2*m) := by
  obtain ⟨S,_,hp,hc⟩ := winner n m
  let T := (S ×ˢ (Finset.univ : Finset Bits)).image (fun z => child z.1 z.2)
  have hT : T.card = 4 * alpha n m := by
    rw [show T.card = _ from Finset.card_image_of_injOn (child_injective.injOn (s:=↑(S ×ˢ (Finset.univ : Finset Bits)))),
      Finset.card_product,hc]
    simp [Bits,Nat.mul_comm]
  have hn' : 0 < n := by omega
  have hp' : 0 < (n:ℝ) := by positivity
  have hsite (x) (hx : x ∈ T) :
      x ∈ square (2*m) ∧ 2 ≤ 2*m ∧ norm2 x < (((2*m:ℕ):ℤ)-2)^2 := by
    obtain ⟨⟨p,b⟩,h,rfl⟩ := Finset.mem_image.mp hx
    have hr := valid_radius hn' (hp.1 p (Finset.mem_product.mp h).1)
    apply site_bound (by omega : 0 < 2*n)
    push_cast
    linarith [child_dist hn' p b, mul_le_mul_of_nonneg_left
      (dist_triangle (anchor (2*n) (child p b)) (anchor n p) 0) hp'.le]
  rw [← hT]
  refine Finset.le_sup (f:=Finset.card) (s:=candidates (2*n) (2*m))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun x hx => (hsite x hx).1),
      fun x hx => (hsite x hx).2,?_⟩)
  intro x hx y hy k _ hk
  obtain ⟨⟨p,b⟩,hxp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨q,c⟩,hyp,rfl⟩ := Finset.mem_image.mp hy
  have hg := valid_gap hn hp (Finset.mem_product.mp hxp).1 (Finset.mem_product.mp hyp).1 hk
  apply pair_guard (by omega : 0 < 2*n)
  push_cast
  have hx' := child_dist hn' p b
  have hy' := child_dist hn' q c
  let a := anchor (2*n) (child p b)
  let d := anchor (2*n) (child q c)
  have h1 := mul_le_mul_of_nonneg_left (dist_triangle4 a (anchor n p) (anchor n q) d) hp'.le
  have h2 := mul_le_mul_of_nonneg_left (dist_triangle4 (anchor n p) a d (anchor n q)) hp'.le
  rw [dist_comm (anchor n q) d] at h1
  rw [dist_comm (anchor n p) a] at h2
  dsimp [a,d] at h1 h2
  rcases lt_abs.mp hg with h|h
  · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end JSP793.Mesh
