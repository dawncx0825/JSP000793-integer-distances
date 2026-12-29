import JSP793.Forbidden
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

lemma cb_area (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = Real.pi*r^2 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]

def thick (S : Set Plane) (x : Plane) :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, (3/4:ℝ)* (Real.pi*r^2) < volume.real (S ∩ closedBall x r)

lemma core {S : Set Plane} (hm : MeasurableSet S) :
    ∃ T ⊆ S, MeasurableSet T ∧ volume T = volume S ∧ ∀ x ∈ T, thick S x := by
  have ha : ∀ᵐ x ∂volume.restrict S, thick S x := by
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume S] with x hx
    have hd := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx
    rw [ENNReal.toReal_one] at hd
    filter_upwards [hd.eventually (lt_mem_nhds (show (3/4:ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin] with r hr hp
    change 0 < r at hp
    dsimp only [Function.comp_apply] at hr
    rw [ENNReal.toReal_div] at hr
    change 3/4 < volume.real (S ∩ closedBall x r) / volume.real (closedBall x r) at hr
    rw [cb_area x hp.le] at hr
    exact (lt_div_iff₀ (by positivity)).mp hr
  obtain ⟨N,hN,hmN,h0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((ae_restrict_iff' hm).mp ha))
  refine ⟨S \ N,diff_subset,hm.diff hmN,?_,fun x hx => ?_⟩
  · apply measure_congr
    filter_upwards [show ∀ᵐ x ∂(volume : Measure Plane), x ∉ N from by
      simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h0] with x hx
    exact propext ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩
  · by_contra h
    exact hx.2 (hN (show ¬ (x ∈ S → thick S x) from fun H => h (H hx.1)))

lemma close_shift {w : Plane} {r : ℝ} (hr : 0 < r) {p : ℝ → Prop} (hp : ∀ᵐ t ∂σ, p t) :
    ∃ t, dist (arc w t) w < r ∧ p t := by
  have ht : Tendsto (arc w) (𝓝 0) (𝓝 w) := by
    simpa only [arc_zero] using (arc_cont w).continuousAt (x:=0) |>.tendsto
  have he : ∀ᶠ t in 𝓝 (0:ℝ), dist (arc w t) w < r ∧ t ∈ seg :=
    (ht.eventually (ball_mem_nhds w hr)).and (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨a,ha,hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  have hh : volume (ball (0:ℝ) a) ≠ 0 := (measure_ball_pos volume _ ha).ne'
  obtain ⟨t,ht',htp⟩ := ((frequently_ae_mem_iff.mpr hh).and_eventually
    ((ae_restrict_iff' (show MeasurableSet seg from measurableSet_Ioo)).mp hp)).exists
  exact ⟨t,(hb t ht').1,htp (hb t ht').2⟩

lemma overlap {S : Set Plane} (hm : MeasurableSet S) {x y : Plane} (hx : thick S x) (hy : thick S y)
    (hd : ∀ᵐ t ∂σ, ∀ᵐ z ∂(volume : Measure Plane),
      ¬ (z ∈ S ∧ z + arc (y-x) t ∈ S)) : False := by
  obtain ⟨r,⟨h1,h2⟩,hp⟩ := ((hx.and hy).and self_mem_nhdsWithin).exists
  change 0 < r at hp
  obtain ⟨t,ht,ht'⟩ := close_shift (show 0 < r/10 by positivity) hd
  let a := arc (y-x) t
  let A := S ∩ closedBall x r
  let B := (fun z => z + a) ⁻¹' (S ∩ closedBall y r)
  have h0 : volume (A ∩ B) = 0 := by
    have h : ∀ᵐ z ∂(volume : Measure Plane), z ∉ A ∩ B :=
      ht'.mono fun z hz h => hz ⟨h.1.1,h.2.1⟩
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h
  have hs : A ∪ B ⊆ closedBall x (r+r/10) := by
    intro z hz
    apply mem_closedBall.mpr
    rcases hz with h|h
    · exact (mem_closedBall.mp h.2).trans (by linarith only [hp])
    · have h3 : dist (z+a) y ≤ r := mem_closedBall.mp h.2
      have h4 : dist y (x+a) < r/10 := by
        rw [dist_comm,add_comm,← dist_sub_eq_dist_add_right]
        exact ht
      rw [← dist_add_right z x a]
      exact (dist_triangle _ y _).trans (add_le_add h3 h4.le)
  have hfin : volume (A ∪ B) ≠ ⊤ := measure_ne_top_of_subset hs measure_closedBall_lt_top.ne
  have he := measureReal_union_add_inter (μ:=volume) (s:=A) (t:=B)
    ((hm.inter measurableSet_closedBall).preimage (measurable_id'.add measurable_const))
    (measure_ne_top_of_subset subset_union_left hfin) (measure_ne_top_of_subset subset_union_right hfin)
  have hb : volume.real B = volume.real (S ∩ closedBall y r) :=
    congrArg ENNReal.toReal (measure_preimage_add_right volume a _)
  have ha : volume.real (A ∩ B) = 0 := by rw [Measure.real,h0,ENNReal.toReal_zero]
  have hl := measureReal_mono (μ:=volume) hs measure_closedBall_lt_top.ne
  rw [cb_area x (by positivity)] at hl
  change (3/4:ℝ)*(Real.pi*r^2) < volume.real A at h1
  linarith only [h1,h2,hl,ha,hb,he,show 0 < Real.pi*r^2 by positivity]
