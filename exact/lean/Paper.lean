import JSP793.Maximum
import JSP793.Refine

/-! The four statements on the first page of the paper.
The right side of the formula uses only the finite weighted counts in Refine. -/
open MeasureTheory Metric Filter Topology
open scoped ENNReal
noncomputable section
namespace JSP793.Paper
set_option maxHeartbeats 1200000

def scale (j : ℕ) := 2^(j+3)

def stage (R : ℝ) (j : ℕ) : ℝ :=
  (Mesh.digit (scale j) ⌊(scale j:ℝ)*R⌋₊ : ℝ) / (scale j:ℝ)^2

def term (R : ℝ) : ℕ → ℝ
  | 0 => stage R 0
  | j+1 => stage R (j+1) - stage R j

lemma scale_ge (j : ℕ) : 5 ≤ scale j :=
  (show 5 ≤ (2:ℕ)^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma stage_eq (R : ℝ) (j : ℕ) : stage R j = Mesh.value R (scale j) := by
  simp only [stage, Mesh.digit_eq, Mesh.value]

lemma double_value {n : ℕ} (hn : 5 ≤ n) {R : ℝ} (hr : 0 ≤ R) :
    Mesh.value R n ≤ Mesh.value R (2*n) := by
  have hm : 2 * ⌊(n:ℝ)*R⌋₊ ≤ ⌊((2*n:ℕ):ℝ)*R⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (show 0 ≤ (n:ℝ)*R by positivity)]
  have h := (Mesh.double (m:=⌊(n:ℝ)*R⌋₊) hn).trans
    (Mesh.alpha_mono (by omega : 5 ≤ 2*n) hm)
  have h' : 4 * (Mesh.alpha n ⌊(n:ℝ)*R⌋₊ : ℝ) ≤
      (Mesh.alpha (2*n) ⌊((2*n:ℕ):ℝ)*R⌋₊ : ℝ) := by exact_mod_cast h
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold Mesh.value
  push_cast at h' ⊢
  generalize Mesh.alpha (2*n) ⌊2*(n:ℝ)*R⌋₊ = z at h' ⊢
  field_simp
  linarith

lemma term_nonneg {R : ℝ} (hr : 0 ≤ R) (j : ℕ) : 0 ≤ term R j := by
  cases j with
  | zero => simp only [term,stage]; positivity
  | succ j =>
    have h : scale (j+1) = 2 * scale j := by
      unfold scale; rw [show j+1+3=j+3+1 by omega,pow_succ,Nat.mul_comm]
    rw [term,stage_eq,stage_eq,h]
    exact sub_nonneg.mpr (double_value (scale_ge _) hr)

lemma telescope (R : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), term R i = stage R j := by
  induction j with
  | zero => simp [term]
  | succ j h => rw [Finset.sum_range_succ,h,term]; ring

lemma scale_top : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp
    (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n 3) tendsto_id)

lemma sum_eq {R : ℝ} (hr : 0 ≤ R) : HasSum (term R) (M R) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (term_nonneg hr) _).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [telescope,stage_eq]
  exact (Mesh.exact_area hr).comp scale_top

/-- Theorem A. Both an attaining witness and the upper bound use volume directly. -/
theorem maximum {c : Plane} {R : ℝ} {D : Set Plane} (hr : 0 ≤ R)
    (hi : ball c R ⊆ D) (ho : D ⊆ closedBall c R) :
    (∀ j, 0 ≤ term R j) ∧ HasSum (term R) (M R) ∧
    Tendsto (Mesh.value R) atTop (𝓝 (M R)) ∧
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)), NullMeasurableSet E volume ∧ E ⊆ D ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ k : ℕ, 0 < k → dist x y ≠ (k:ℝ)) ∧
      volume E = ENNReal.ofReal (∑' j, term R j) ∧
      ∀ F : Set Plane, NullMeasurableSet F volume → F ⊆ D →
        (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ k : ℕ, 0 < k → dist x y ≠ (k:ℝ)) →
        volume F ≤ volume E := by
  refine ⟨term_nonneg hr,sum_eq hr,Mesh.exact_area hr,?_⟩
  have a : M R ∈ LebAreas D := (disk_areas hi ho).symm ▸ Max.attain hr
  obtain ⟨E,hm,he,ha,hv⟩ := a
  have hf : volume E ≠ ⊤ := measure_ne_top_of_subset (he.trans ho) (measure_closedBall_lt_top (μ:=volume)).ne
  refine ⟨E,hm,he,ha,?_,?_⟩
  · rw [(sum_eq hr).tsum_eq,← hv,area,Measure.real,ENNReal.ofReal_toReal hf]
  · intro F hF hs hd
    have hb : area F ∈ LebAreas D := ⟨F,hF,hs,hd,rfl⟩
    rw [disk_areas hi ho] at hb
    apply (ENNReal.toReal_le_toReal
      (measure_ne_top_of_subset (hs.trans ho) (measure_closedBall_lt_top (μ:=volume)).ne) hf).mp
    exact (le_csSup (bounded R) hb).trans_eq hv.symm

/-- For the open disk the partial sums have explicit finite square witnesses. -/
theorem squares {R : ℝ} (hr : 0 ≤ R) (j : ℕ) :
    ∃ S : Finset Mesh.Site, MeasurableSet (Mesh.region (scale j) S) ∧
      Mesh.region (scale j) S ⊆ ball 0 R ∧ Avoids (Mesh.region (scale j) S) ∧
      area (Mesh.region (scale j) S) = ∑ i ∈ Finset.range (j+1), term R i := by
  rw [telescope,stage_eq]
  exact Mesh.safe_region (scale_ge j) hr

/-- Theorem B, first part. Every partial sum is itself an attainable area. -/
theorem realization {c : Plane} {R : ℝ} {D : Set Plane} (hr : 0 ≤ R)
    (hi : ball c R ⊆ D) (ho : D ⊆ closedBall c R) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), term R i) = Mesh.value R (scale j) ∧
    (∑ i ∈ Finset.range (j+1), term R i) ∈ LebAreas D := by
  rw [telescope,stage_eq,disk_areas hi ho]
  exact ⟨rfl,Mesh.safe (scale_ge j) hr⟩

/-- Theorem B, second part. The partial sums converge uniformly from below. -/
theorem uniform (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) :
    ∃ J : ℕ, ∀ j, J ≤ j → ∀ R : ℝ, 0 ≤ R → R ≤ L →
      0 ≤ M R - ∑ i ∈ Finset.range (j+1), term R i ∧
      M R - ∑ i ∈ Finset.range (j+1), term R i < ε := by
  obtain ⟨N,hN⟩ := uniform_disk L ε hL he
  apply eventually_atTop.1
  filter_upwards [scale_top.eventually (eventually_ge_atTop N)] with j hj
  intro R hr hl
  rw [telescope,stage_eq]
  obtain ⟨ha,hb⟩ := hN _ hj R hr hl
  exact ⟨sub_nonneg.mpr ha,by linarith⟩

-- Theorem C is Max.maximizing_compact in Maximum.lean.
-- Corollary D is small_any_disk in AnyDisk.lean.
end JSP793.Paper
