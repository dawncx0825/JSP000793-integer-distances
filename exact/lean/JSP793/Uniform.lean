import JSP793.Limit

noncomputable section
open MeasureTheory Filter Real
namespace JSP793

lemma disk_area {r : ℝ} (hr : 0 ≤ r) :
    area (Metric.ball 0 r) = π*r^2 := by
  unfold area Measure.real
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

theorem small_disk {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    M r = π*r^2 ∧ π*r^2 ∈ Areas r := by
  have hw : π*r^2 ∈ Areas r := by
    refine ⟨Metric.ball 0 r, measurableSet_ball, Set.Subset.rfl, ?_, disk_area hr⟩
    intro x hx y hy _ k hk he
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith [dist_triangle_right x y 0, Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
  refine ⟨le_antisymm (csSup_le ⟨_,hw⟩ ?_) (le_csSup (bounded r) hw),hw⟩
  rintro _ ⟨E,_,hs,_,rfl⟩
  rw [← disk_area hr]
  exact measureReal_mono hs measure_ball_lt_top.ne

lemma annulus {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    M R ≤ M r + π*(R^2-r^2) := by
  apply csSup_le ⟨_,area_zero _⟩
  rintro _ ⟨E,hE,he,ha,rfl⟩
  let F : Set Plane := E ∩ Metric.ball 0 r
  have hf : area F ∈ Areas r := ⟨F,hE.inter measurableSet_ball,Set.inter_subset_right,
    fun x hx y hy => ha x hx.1 y hy.1,rfl⟩
  have hF : volume F ≠ ⊤ :=
    measure_ne_top_of_subset (Set.inter_subset_right (s:=E)) measure_ball_lt_top.ne
  have hb : Metric.ball (0:Plane) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball h
  have hs : E \ F ⊆ Metric.ball 0 R \ Metric.ball 0 r :=
    fun x hx => ⟨he hx.1, fun h' => hx.2 ⟨hx.1,h'⟩⟩
  have hm := measureReal_mono (μ:=volume) hs
    (measure_ne_top_of_subset Set.diff_subset measure_ball_lt_top.ne)
  rw [measureReal_diff hb measurableSet_ball measure_ball_lt_top.ne] at hm
  have h0 : area E - area F ≤ area (Metric.ball 0 R) - area (Metric.ball 0 r) :=
    (le_measureReal_diff hF).trans hm
  rw [disk_area hr,disk_area (hr.trans h)] at h0
  have h1 : area F ≤ M r := le_csSup (bounded _) hf
  linarith

/-- A single mesh threshold works simultaneously for all radii in a bounded interval. -/
theorem uniform_disk (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ R : ℝ, 0 ≤ R → R ≤ L →
      Mesh.value R n ≤ M R ∧ M R < Mesh.value R n + ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4*π*L/ε)
  have hd0 : (0:ℝ) < d := lt_trans (by positivity) hd
  let I := Finset.range (⌊L*(d:ℝ)⌋₊+1)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, ∀ R : ℝ, (i:ℝ)/d ≤ R →
      M (i/d) - ε/2 < Mesh.value R n := by
    apply (eventually_all_finset I).mpr
    exact fun i _ => Mesh.eventual_lower (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 5))
  refine ⟨N,?_⟩
  intro n hn R hr hrl
  obtain ⟨hu,h5⟩ := hN n hn
  refine ⟨le_csSup (bounded R) (Mesh.safe h5 hr),?_⟩
  let i := ⌊R*(d:ℝ)⌋₊
  have hi : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hrl hd0.le)))
  let r := (i:ℝ)/d
  have hr0 : 0 ≤ r := by unfold r; positivity
  have h1 : r ≤ R := (div_le_iff₀ hd0).mpr (Nat.floor_le (by positivity))
  have h2 : R-r ≤ 1/(d:ℝ) := by
    have hh : R*(d:ℝ) < i+1 := Nat.lt_floor_add_one _
    rw [sub_le_iff_le_add,show 1/(d:ℝ)+r = (1+i)/d by unfold r; ring,le_div_iff₀ hd0]
    linarith
  have h3 : π*(R^2-r^2) ≤ ε/2 := by
    have hh := mul_le_mul h2 (show R+r ≤ 2*L by linarith) (by linarith) (by positivity)
    have hs : π*(1/(d:ℝ)*(2*L)) < ε/2 := by
      have h4 := (div_lt_iff₀ hε).mp hd
      field_simp
      linarith
    linarith [mul_le_mul_of_nonneg_left hh pi_pos.le]
  have h4 : M r - ε/2 < Mesh.value R n := hu i hi R h1
  linarith [annulus hr0 h1]

end JSP793
