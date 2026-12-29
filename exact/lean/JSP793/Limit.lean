import JSP793.Encoding
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open MeasureTheory Filter Topology
namespace JSP793.Mesh

lemma margins {K : Set Plane} {R : ℝ} (hK : IsCompact K)
    (hsub : K ⊆ Metric.ball 0 R) (havoid : Avoids K) :
    ∃ η : ℝ, 0 < η ∧ (∀ x ∈ K, dist x 0 + η < R) ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ k : ℕ, 0 < k → η < |dist x y - (k:ℝ)| := by
  let T := (fun x : Plane => dist x 0) '' K
  let U := (fun x : Plane × Plane => dist x.1 x.2) '' (K ×ˢ K)
  let F := (fun k : ℕ => (k:ℝ)) '' {k | 0 < k}
  have hF : IsClosed F := Nat.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have hT : IsCompact T := hK.image (by fun_prop)
  have hU : IsCompact U := (hK.prod hK).image (by fun_prop)
  have ht : T ⊆ Set.Iio R := by
    rintro _ ⟨x,hx,rfl⟩
    exact Metric.mem_ball.mp (hsub hx)
  have hu : U ⊆ Fᶜ := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ ⟨k,hk,h⟩
    change (k:ℝ) = dist x y at h
    change 0 < k at hk
    by_cases he : x = y
    · subst y
      simp [hk.ne'] at h
    exact havoid x hx y hy he k hk h.symm
  obtain ⟨a,ha,h1⟩ := hT.exists_cthickening_subset_open isOpen_Iio ht
  obtain ⟨b,hb,h2⟩ := hU.exists_cthickening_subset_open hF.isOpen_compl hu
  refine ⟨min a b,lt_min ha hb,?_,?_⟩
  · intro x hx
    apply h1
    apply Metric.mem_cthickening_of_dist_le _ (dist x 0) a T ⟨x,hx,rfl⟩
    rw [Real.dist_eq, add_sub_cancel_left,abs_of_pos (lt_min ha hb)]
    exact min_le_left _ _
  · intro x hx y hy k hk
    by_contra! h
    apply h2 (Metric.mem_cthickening_of_dist_le (k:ℝ) (dist x y) b U
      ⟨(x,y),⟨hx,hy⟩,rfl⟩ ?_) ⟨k,hk,rfl⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact h.trans (min_le_right _ _)

lemma cover {n : ℕ} (hn : 0 < n) {K : Set Plane} {η R : ℝ}
    (hnη : 8 < (n:ℝ)*η) (hr : ∀ x ∈ K, dist x 0 + η < R)
    (hg : ∀ x ∈ K, ∀ y ∈ K, ∀ k : ℕ, 0 < k → η < |dist x y - (k:ℝ)|) :
    area K ≤ value R n := by
  classical
  let m := ⌊(n:ℝ)*R⌋₊
  have hn' : (0:ℝ) < n := by positivity
  have hcell (x : Plane) : x ∈ cell n (index n x) := (index_iff hn).mpr rfl
  have hsite (x : Plane) (hx : x ∈ K) :
      index n x ∈ square m ∧ 2 ≤ m ∧ norm2 (index n x) < ((m:ℤ)-2)^2 := by
    apply site_bound hn
    have h1 := (le_div_iff₀ hn').mp (near hn (hcell x))
    have h2 : (n:ℝ)*R < m+1 := Nat.lt_floor_add_one _
    linarith [mul_lt_mul_of_pos_left (hr x hx) hn',
      mul_le_mul_of_nonneg_left (dist_triangle_left (anchor n (index n x)) 0 x) hn'.le]
  let S := (square m).filter fun p => ∃ x ∈ K, index n x = p
  have hs : S ∈ candidates n m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hp).2
      exact (hsite x hx).2
    · intro p hp q hq k _ hk
      obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨y,hy,rfl⟩ := (Finset.mem_filter.mp hq).2
      apply pair_guard hn
      have h := mul_lt_mul_of_pos_left (hg x hx y hy k hk) hn'
      have hmul : ∀ x : ℝ, (n:ℝ)*|x| = |(n:ℝ)*x| := by intro x; rw [abs_mul, abs_of_pos hn']
      rw [hmul, mul_sub] at h
      have h1 := abs_le.mp (change_dist hn (hcell x) (hcell y))
      rcases lt_abs.mp h with h2|h2
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have hsub : K ⊆ region n S := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨index n x,Finset.mem_filter.mpr ⟨(hsite x hx).1,x,hx,rfl⟩,hcell x⟩
  have hfin : volume (region n S) ≠ ⊤ := by
    unfold region
    exact (measure_biUnion_lt_top S.finite_toSet (fun p _ => by rw [cell_vol]; finiteness)).ne
  have hcard : S.card ≤ alpha n m := Finset.le_sup (f:=Finset.card) hs
  calc
    area K ≤ area (region n S) := measureReal_mono hsub hfin
    _ = _ := region_area hn S
    _ ≤ value R n := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)

lemma eventual_lower {R a : ℝ} (ha : a < M R) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℝ, R ≤ S → a < value S n := by
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun n _ _ => ha0.trans_le (by unfold value; positivity)
    obtain ⟨b,⟨E,hE,hsub,havoid,rfl⟩,hab⟩ := exists_lt_of_lt_csSup (show (Areas R).Nonempty from
      ⟨0,area_zero _⟩) ha
    have hfin := (measure_mono hsub |>.trans_lt (measure_ball_lt_top (μ:=volume))).ne
    have hab' : ENNReal.ofReal a < volume E := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ha0) hfin).mpr hab
    obtain ⟨K,hKE,hK,hvol⟩ := hE.exists_lt_isCompact_of_ne_top hfin hab'
    have hKfin := (measure_mono hKE).trans_lt (lt_top_iff_ne_top.mpr hfin)
    have hlt : a < area K := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ha0) hKfin.ne).mp hvol
    obtain ⟨η,hη,hr,hg⟩ := margins hK (hKE.trans hsub)
      (fun x hx y hy => havoid x (hKE hx) y (hKE hy))
    filter_upwards [eventually_gt_atTop (0:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (8/η))] with n hn hh
    intro S hS
    exact hlt.trans_le (cover hn ((div_lt_iff₀ hη).mp hh) (fun x hx => (hr x hx).trans_le hS) hg)

theorem exact_area {R : ℝ} (hR : 0 ≤ R) : Tendsto (value R) atTop (𝓝 (M R)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact (eventual_lower ha).mono fun _ h => h _ le_rfl
  · intro a ha
    filter_upwards [eventually_ge_atTop (5:ℕ)] with n hn
    exact lt_of_le_of_lt (le_csSup (bounded R) (safe hn hR)) ha

end JSP793.Mesh
