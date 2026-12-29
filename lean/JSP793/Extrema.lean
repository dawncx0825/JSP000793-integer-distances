import Erdos953Formalization.MeasureReduction
import Erdos953Formalization.RobustPointBound
import Erdos953Formalization.PoissonFormula

noncomputable section
open MeasureTheory Erdos953Formalization Real
namespace JSP793

def Areas (R : ℝ) : Set ℝ :=
  {a | ∃ E : Set Plane, MeasurableSet E ∧ E ⊆ Metric.ball 0 R ∧
    NoPositiveIntegerDistances E ∧ area E = a}

def Counts (R δ : ℝ) : Set ℝ :=
  {c | ∃ P : Finset Plane, (∀ x ∈ P, dist x 0 < R) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → AwayFromIntegers δ (dist x y)) ∧ (P.card : ℝ) = c}

/-- Open disk, Euclidean distance and Lebesgue area. -/
def M (R : ℝ) := sSup (Areas R)

/-- Real supremum of the possible finite cardinalities. -/
def N (R δ : ℝ) := sSup (Counts R δ)

lemma upper : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    (∀ a ∈ Areas R, a ≤ π * C * sqrt R) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1/10 → ∀ c ∈ Counts R δ, c ≤ C * (δ^2)⁻¹ * sqrt R := by
  obtain ⟨C,hC,h⟩ := robust_finite_bound_from_poisson
    (K_besselPoissonFormula_of_circleAverageFormulaPos
      PoissonKernelCircleAverageFormulaPos_residue)
  refine ⟨C,hC,fun R hR => ⟨?_,?_⟩⟩
  · rintro _ ⟨E,hE,hb,hd,rfl⟩
    exact admissible_area_le_of_robust_bound hC h hR E
      ⟨hE,hb.trans Metric.ball_subset_closedBall,hd⟩
  · rintro δ hd hs _ ⟨P,hb,hsep,rfl⟩
    exact h R δ P hR hd hs ⟨fun x hx => (hb x hx).le,hsep⟩

lemma thicken {R δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/100000000) (P : Finset Plane)
    (hb : ∀ x ∈ P, dist x 0 + 1 < R)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → AwayFromIntegers δ (dist x y)) :
    (P.card : ℝ) * (π * (δ/4)^2) ∈ Areas R := by
  let F : Plane → Set Plane := fun x => Metric.closedBall x (δ/4)
  have hm (x : Plane) : MeasurableSet (F x) := measurableSet_closedBall
  have hdis : Set.PairwiseDisjoint (↑P) F := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    have h1 := Metric.mem_closedBall.mp hu
    have h2 := Metric.mem_closedBall.mp hv
    have h3 := away_zero_le_abs (hsep x hx y hy hne)
    rw [abs_of_nonneg dist_nonneg] at h3
    linarith [dist_triangle x u y, dist_comm x u]
  refine ⟨⋃ x ∈ P, F x, P.measurableSet_biUnion (fun x _ => hm x), ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x,hx,hux⟩ := Set.mem_iUnion₂.mp hu
    have h1 := Metric.mem_closedBall.mp hux
    apply Metric.mem_ball.mpr
    linarith [hb x hx,dist_triangle u x 0]
  · intro u hu v hv _ n hn he
    obtain ⟨x,hx,hux⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨y,hy,hvy⟩ := Set.mem_iUnion₂.mp hv
    have h1 := Metric.mem_closedBall.mp hux
    have h2 := Metric.mem_closedBall.mp hvy
    by_cases h : x = y
    · subst y
      have h3 : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith [dist_triangle u x v,dist_comm x v]
    · have h3 := hsep x hx y hy h (n : ℤ)
      rw [Int.cast_natCast, ← he] at h3
      rcases le_abs.mp h3 with h4|h4 <;>
        linarith [dist_triangle4 x u v y,dist_triangle4 u x y v,dist_comm x u,dist_comm y v]
  · change volume.real (⋃ x ∈ P, F x) = _
    rw [measureReal_biUnion_finset hdis (fun x _ => hm x)
      (fun x _ => (volume_closedBall_plane_lt_top x (δ/4)).ne)]
    have ha (x : Plane) : volume.real (F x) = π * (δ/4)^2 :=
      area_closedBall_plane_eq_pi_mul_sq x (by positivity)
    simp [ha]

end JSP793
