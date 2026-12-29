import JSP793.Disk

/-! Integer-only finite optimization at mesh 1/n. Loops are harmless for n ≥ 5. -/
namespace JSP793.Mesh

abbrev Site := ℤ × ℤ

def square (m : ℕ) : Finset Site :=
  (Finset.Icc (-(m:ℤ)) m) ×ˢ (Finset.Icc (-(m:ℤ)) m)

def norm2 (p : Site) : ℤ := p.1^2 + p.2^2

def permitted (n m : ℕ) (S : Finset Site) : Prop :=
  (∀ p ∈ S, 2 ≤ m ∧ norm2 p < ((m:ℤ)-2)^2) ∧
  ∀ p ∈ S, ∀ q ∈ S, ∀ k ∈ Finset.range (2*m+1), 0 < k →
    norm2 (p-q) < ((n:ℤ)*k-4)^2 ∨ ((n:ℤ)*k+4)^2 < norm2 (p-q)

instance (n m : ℕ) (S : Finset Site) : Decidable (permitted n m S) := by
  unfold permitted
  infer_instance

def candidates (n m : ℕ) := (square m).powerset.filter (permitted n m)

def alpha (n m : ℕ) : ℕ := (candidates n m).sup Finset.card

theorem winner (n m : ℕ) :
    ∃ S, S ⊆ square m ∧ permitted n m S ∧ S.card = alpha n m := by
  have h : (candidates n m).Nonempty := ⟨∅, by simp [candidates, permitted]⟩
  obtain ⟨S,hS,e⟩ := Finset.exists_mem_eq_sup (candidates n m) h Finset.card
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hS
  exact ⟨S, Finset.mem_powerset.mp hs, hp, e.symm⟩

noncomputable section
open MeasureTheory

def anchor (n : ℕ) (p : Site) : Plane := !₂[(p.1:ℝ)/n, (p.2:ℝ)/n]

def cell (n : ℕ) (p : Site) : Set Plane :=
  {x | ∀ i, anchor n p i ≤ x i ∧ x i < anchor n p i + 1/n}

def index (n : ℕ) (x : Plane) : Site :=
  (⌊(n:ℝ)*x 0⌋, ⌊(n:ℝ)*x 1⌋)

lemma index_iff {n : ℕ} (hn : 0 < n) {x : Plane} {p : Site} :
    x ∈ cell n p ↔ index n x = p := by
  have h : (0:ℝ) < n := by positivity
  have hcoord (i : Fin 2) (a : ℤ) :
      (a:ℝ)/n ≤ x i ∧ x i < (a:ℝ)/n + 1/n ↔ ⌊(n:ℝ)*x i⌋ = a := by
    rw [← add_div, div_le_iff₀ h, lt_div_iff₀ h, Int.floor_eq_iff, mul_comm]
  change (∀ i, _) ↔ _
  rw [Fin.forall_fin_two, Prod.ext_iff]
  exact and_congr (hcoord 0 _) (hcoord 1 _)

lemma cell_meas (n : ℕ) (p : Site) : MeasurableSet (cell n p) := by
  change MeasurableSet {x : Plane | ∀ i, anchor n p i ≤ x i ∧ x i < anchor n p i + 1/n}
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have h : Measurable (fun x : Plane => x i) := (by fun_prop : Continuous (fun x : Plane => x i)).measurable
  exact (measurableSet_Ico (a:=anchor n p i) (b:=anchor n p i + 1/n)).preimage h

lemma cell_vol (n : ℕ) (p : Site) :
    volume (cell n p) = ENNReal.ofReal (1/(n:ℝ)) ^ 2 := by
  let a : Fin 2 → ℝ := fun i => anchor n p i
  let b : Fin 2 → ℝ := fun i => a i + 1/n
  let box := Set.pi Set.univ (fun i => Set.Ico (a i) (b i))
  have he : cell n p = WithLp.ofLp ⁻¹' box := by
    ext x
    simp [cell,box,Set.mem_pi,b,a]
  have hm : MeasurableSet box := MeasurableSet.pi (Set.countable_univ) (fun _ _ => measurableSet_Ico)
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet,
    Real.volume_pi_Ico]
  simp [b,sq]

lemma near {n : ℕ} (hn : 0 < n) {p : Site} {x : Plane} (h : x ∈ cell n p) :
    dist x (anchor n p) ≤ 2/(n:ℝ) := by
  have hc (i : Fin 2) : dist (x i) (anchor n p i) ≤ 1/(n:ℝ) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h i).1)]
    linarith [(h i).2]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [show 2/(n:ℝ) = 2*(1/n) by ring]
  nlinarith [pow_le_pow_left₀ dist_nonneg (hc 0) 2, pow_le_pow_left₀ dist_nonneg (hc 1) 2]

def region (n : ℕ) (S : Finset Site) := ⋃ p ∈ S, cell n p

lemma region_meas (n : ℕ) (S : Finset Site) : MeasurableSet (region n S) :=
  S.measurableSet_biUnion fun p _ => cell_meas n p

lemma region_area {n : ℕ} (hn : 0 < n) (S : Finset Site) :
    area (region n S) = (S.card:ℝ)/(n:ℝ)^2 := by
  have hdis : Set.PairwiseDisjoint (↑S) (cell n) := by
    intro p _ q _ h
    exact Set.disjoint_left.mpr fun _ hp hq => h (((index_iff hn).mp hp).symm.trans
      ((index_iff hn).mp hq))
  unfold area region
  rw [measureReal_biUnion_finset hdis (fun p _ => cell_meas n p)
    (fun p _ => by rw [cell_vol]; finiteness)]
  simp [Measure.real, cell_vol, ENNReal.toReal_pow, div_eq_mul_inv]

lemma dist_scaled {n : ℕ} (hn : 0 < n) (p q : Site) :
    ((n:ℝ)*dist (anchor n p) (anchor n q))^2 = (norm2 (p-q) : ℝ) := by
  rw [mul_pow, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs, anchor, norm2]
  field_simp

lemma rad_scaled {n : ℕ} (hn : 0 < n) (p : Site) :
    ((n:ℝ)*dist (anchor n p) 0)^2 = (norm2 p:ℝ) := by
  have h : anchor n 0 = 0 := by ext i; fin_cases i <;> simp [anchor]
  simpa [h] using dist_scaled hn p 0

end
end JSP793.Mesh
