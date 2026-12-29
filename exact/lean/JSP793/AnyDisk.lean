import JSP793.Uniform

noncomputable section
open MeasureTheory Metric Filter Topology
namespace JSP793

/-- Completion of volume allows arbitrary Lebesgue measurable sets.
The disk can contain any portion of its boundary. -/
def LebAreas (D : Set Plane) : Set ℝ :=
  {a | ∃ E : Set Plane, NullMeasurableSet E volume ∧ E ⊆ D ∧ Avoids E ∧ area E = a}

lemma shift_avoids {E : Set Plane} (h : Avoids E) (z : Plane) :
    Avoids ((fun x => x + z) ⁻¹' E) := by
  intro x hx y hy hxy k hk hd
  exact h (x+z) hx (y+z) hy (fun e => hxy (add_right_cancel e)) k hk
    ((dist_add_right x y z).trans hd)

theorem disk_areas {c : Plane} {R : ℝ} {D : Set Plane}
    (hi : ball c R ⊆ D) (ho : D ⊆ closedBall c R) : LebAreas D = Areas R := by
  ext a
  constructor
  · rintro ⟨E,hE,hsub,ha,rfl⟩
    obtain ⟨F,hFE,hF,he⟩ := hE.exists_measurable_subset_ae_eq
    let U := F ∩ ball c R
    have hu : U ⊆ E := Set.inter_subset_left.trans hFE
    have hn : ∀ᵐ x ∂(volume : Measure Plane), x ∉ sphere c R := by
      simpa only [ae_iff, not_not, Set.setOf_mem_eq] using Measure.addHaar_sphere volume c R
    have hvol : volume U = volume E := by
      apply measure_congr
      filter_upwards [hn,he] with x hx heq
      change (x ∈ F) = (x ∈ E) at heq
      apply propext
      refine ⟨@hu x,fun h => ⟨heq.symm ▸ h, mem_ball.mpr ?_⟩⟩
      exact lt_of_le_of_ne (mem_closedBall.mp (ho (hsub h))) (fun e => hx (mem_sphere.mpr e))
    refine ⟨(fun x => x + c) ⁻¹' U, (hF.inter measurableSet_ball).preimage (by fun_prop), ?_,
      shift_avoids (E:=U) (fun x hx y hy => ha x (hu hx) y (hu hy)) c, ?_⟩
    · intro x hx
      have h : dist (x+c) c < R := mem_ball.mp hx.2
      apply mem_ball.mpr
      rw [← dist_add_right x (0:Plane) c,zero_add]
      exact h
    · unfold area Measure.real
      rw [measure_preimage_add_right,hvol]
  · rintro ⟨E,hE,hsub,ha,rfl⟩
    refine ⟨(fun x => x + -c) ⁻¹' E, (hE.preimage (by fun_prop)).nullMeasurableSet, ?_,
      shift_avoids ha (-c), ?_⟩
    · intro x hx
      apply hi
      have h : dist (x + -c) 0 < R := mem_ball.mp (hsub hx)
      apply mem_ball.mpr
      rw [← dist_add_right x c (-c),add_neg_cancel]
      exact h
    · unfold area Measure.real
      rw [measure_preimage_add_right]

theorem any_disk {c : Plane} {R : ℝ} {D : Set Plane}
    (hR : 0 ≤ R) (hi : ball c R ⊆ D) (ho : D ⊆ closedBall c R) :
    Tendsto (fun n : ℕ => (Mesh.alpha n ⌊(n:ℝ)*R⌋₊ : ℝ)/(n:ℝ)^2)
      atTop (𝓝 (sSup (LebAreas D))) := by
  rw [disk_areas hi ho]
  exact Mesh.exact_area hR

theorem small_any_disk {c : Plane} {R : ℝ} {D : Set Plane}
    (hR : 0 ≤ R) (hr : R ≤ 1/2) (hi : ball c R ⊆ D) (ho : D ⊆ closedBall c R) :
    IsGreatest (LebAreas D) (Real.pi * R^2) := by
  rw [disk_areas hi ho]
  obtain ⟨he,hm⟩ := small_disk hR hr
  refine ⟨hm, fun _ hx => ?_⟩
  exact (le_csSup (bounded R) hx).trans_eq he

end JSP793
