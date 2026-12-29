import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic

/-! The open-disk problem, independent of any order-of-growth estimates. -/
noncomputable section
open MeasureTheory
namespace JSP793

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Avoids (E : Set Plane) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ k : ℕ, 0 < k → dist x y ≠ (k : ℝ)

def area (E : Set Plane) : ℝ := volume.real E

def Areas (R : ℝ) : Set ℝ :=
  {a | ∃ E : Set Plane, MeasurableSet E ∧ E ⊆ Metric.ball 0 R ∧
    Avoids E ∧ area E = a}

def M (R : ℝ) := sSup (Areas R)

lemma area_zero (R : ℝ) : 0 ∈ Areas R := by
  refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, ?_, ?_⟩
  · simp [Avoids]
  · simp [area]

lemma bounded (R : ℝ) : BddAbove (Areas R) := by
  refine ⟨area (Metric.ball 0 R), ?_⟩
  rintro _ ⟨_,_,h,_,rfl⟩
  exact measureReal_mono h measure_ball_lt_top.ne

end JSP793
