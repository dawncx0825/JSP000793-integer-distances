import JSP793.Density
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def flag (S : Set Plane) : Fn := S.indicator (fun _ => (1:ℝ))

lemma flag_pos (S : Set Plane) : posSet (flag S) = S := by
  ext x
  by_cases hx : x ∈ S <;> simp [posSet,flag,hx]

lemma flag_disk {R : ℝ} {S : Set Plane} (hm : MeasurableSet S) (hs : S ⊆ dom R) :
    OnDisk R (flag S) := by
  refine ⟨⟨measurable_const.indicator hm,fun x => ?_,fun x => ?_⟩,fun x hx => ?_⟩
  · by_cases h : x ∈ S <;> simp [flag,h]
  · by_cases h : x ∈ S <;> simp [flag,h]
  · exact indicator_of_notMem (fun h => hx (hs h)) _

lemma flag_mass {R : ℝ} {S : Set Plane} (hm : MeasurableSet S) (hs : S ⊆ dom R) :
    (∫ x, flag S x ∂diskμ R) = area S := by
  rw [flag,integral_indicator hm,diskμ,Measure.restrict_restrict hm,
    inter_eq_self_of_subset_left hs,integral_const]
  simp [area,Measure.real,smul_eq_mul]

open scoped symmDiff

/-- Every maximizing sequence has a subsequence converging in area of the
symmetric difference to an admissible maximizer. -/
theorem maximizing_compact {R : ℝ} (E : ℕ → Set Plane)
    (hm : ∀ n, MeasurableSet (E n)) (hs : ∀ n, E n ⊆ dom R)
    (ha : ∀ n, Avoids (E n)) (he : Tendsto (fun n => area (E n)) atTop (𝓝 (M R))) :
    ∃ T : Set Plane, MeasurableSet T ∧ T ⊆ dom R ∧ Avoids T ∧ area T = M R ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => area (E (φ n) ∆ T)) atTop (𝓝 0) := by
  let u (n : ℕ) := flag (E n)
  have hu (n) : OnDisk R (u n) := flag_disk (hm n) (hs n)
  obtain ⟨φ,hφ,f,hf,ht⟩ := compact_disk hu
  have hmass : (∫ x, f x ∂diskμ R) = M R := by
    have hl := ht _ (memLp_const (1:ℝ))
    simp only [mul_one,Function.comp_apply] at hl
    apply tendsto_nhds_unique hl
    apply (he.comp hφ.tendsto_atTop).congr'
    exact Eventually.of_forall fun n => (flag_mass (hm (φ n)) (hs (φ n))).symm
  let S := posSet f
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf.meas
  have hsub : S ⊆ dom R := by
    intro x hx
    by_contra hnot
    exact (show 0 < f x from hx).ne' (hf.off x hnot)
  have hle : M R ≤ area S := by
    rw [← hmass,← flag_mass hS hsub]
    apply integral_mono hf.toUnitFn.int (flag_disk hS hsub).toUnitFn.int
    intro x
    by_cases hx : x ∈ S
    · rw [flag,indicator_of_mem hx]; exact hf.le x
    · rw [flag,indicator_of_notMem hx]; exact le_of_not_gt hx
  obtain ⟨T,hTS,hT,hvol,hth⟩ := core hS
  have had : Avoids T := by
    intro x hx y hy _ k hk hxy
    have hw : ‖y-x‖ = (k:ℝ) := by rw [← dist_eq_norm,dist_comm,hxy]
    have hva (n) : Avoids (posSet ((u ∘ φ) n)) := by
      change Avoids (posSet (flag (E (φ n))))
      rw [flag_pos]
      exact ha _
    exact overlap hS (hth x hx) (hth y hy)
      (no_overlap (fun n => hu (φ n)) hva hf ht hk hw)
  have hmem : area T ∈ Areas R := ⟨T,hT,hTS.trans hsub,had,rfl⟩
  have eq : area T = M R := le_antisymm (le_csSup (bounded R) hmem)
    (hle.trans_eq (congrArg ENNReal.toReal hvol.symm))
  refine ⟨T,hT,hTS.trans hsub,had,eq,φ,hφ,?_⟩
  have hlim : Tendsto (fun n => area (E (φ n) ∩ S)) atTop (𝓝 (M R)) := by
    have hi := ht (flag S) (flag_disk hS hsub).lp
    have hprod : (∫ x, f x * flag S x ∂diskμ R) = M R := by
      rw [← hmass]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ S
      · simp [flag,hx]
      · have h0 : f x = 0 := le_antisymm (le_of_not_gt hx) (hf.pos x)
        simp [h0]
    rw [hprod] at hi
    apply hi.congr'
    refine Eventually.of_forall fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← flag_mass ((hm (φ n)).inter hS) (inter_subset_left.trans (hs (φ n)))]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ E (φ n) <;> by_cases hy : x ∈ S <;> simp [u,flag,hx,hy]
  have hfin : volume S ≠ ⊤ := measure_ne_top_of_subset hsub measure_ball_lt_top.ne
  have heq : volume (S \ T) = 0 := by
    rw [measure_diff hTS hT.nullMeasurableSet (measure_ne_top_of_subset hTS hfin), hvol,
        tsub_self]
  have hal : ∀ᵐ x ∂(volume : Measure Plane), x ∈ S → x ∈ T := by
    rw [ae_iff]; simpa only [_root_.not_imp,Set.diff_eq] using heq
  have hl' := ((he.comp hφ.tendsto_atTop).sub hlim).add
    ((tendsto_const_nhds (x:=M R) (f:=atTop (α:=ℕ))).sub hlim)
  rw [sub_self,zero_add] at hl'
  apply hl'.congr'
  refine Eventually.of_forall fun n => ?_
  let A := E (φ n)
  have hA : volume A ≠ ⊤ := measure_ne_top_of_subset (hs (φ n)) measure_ball_lt_top.ne
  have hB : volume T ≠ ⊤ := measure_ne_top_of_subset hTS hfin
  have hc : volume.real (A ∩ S) = volume.real (A ∩ T) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hal] with x hx using propext
      ⟨fun h => ⟨h.1,hx h.2⟩,fun h => ⟨h.1,hTS h.2⟩⟩
  have h1 := measureReal_inter_add_diff (s:=A) hT hA
  have h2 := measureReal_inter_add_diff (s:=T) (hm (φ n)) hB
  rw [inter_comm] at h2
  change volume.real A - volume.real (A ∩ S) + (M R - volume.real (A ∩ S)) = volume.real (A ∆ T)
  rw [measureReal_symmDiff_eq (hm (φ n)) hT hA hB]
  change volume.real T = M R at eq
  dsimp [A] at *
  linarith

lemma attain {R : ℝ} (hR : 0 ≤ R) : M R ∈ Areas R := by
  have h (n : ℕ) : Mesh.value R (n+5) ∈ Areas R := Mesh.safe (by omega) hR
  choose E hm hs ha he using h
  have H : Tendsto (fun n : ℕ => n + 5) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 5) tendsto_id
  obtain ⟨T,hT,hsT,haT,heT,_⟩ := maximizing_compact E hm hs ha
    (((Mesh.exact_area hR).comp H).congr' (Eventually.of_forall fun n => (he n).symm))
  exact ⟨T,hT,hsT,haT,heT⟩

end JSP793.Max

namespace JSP793

/-- On every disk the sequence of finite graph optima converges to an attained
maximum among all Lebesgue measurable subsets avoiding positive integer distances. -/
theorem largest_area {c : Plane} {R : ℝ} {D : Set Plane} (hR : 0 ≤ R)
    (hi : ball c R ⊆ D) (ho : D ⊆ closedBall c R) :
    ∃ a : ℝ, IsGreatest (LebAreas D) a ∧
      Tendsto (fun n : ℕ => (Mesh.alpha n ⌊(n:ℝ)*R⌋₊ : ℝ)/(n:ℝ)^2) atTop (𝓝 a) := by
  rw [disk_areas hi ho]
  exact ⟨M R, ⟨Max.attain hR, fun _ h => le_csSup (bounded R) h⟩, Mesh.exact_area hR⟩

end JSP793

namespace JSP793

noncomputable def graphLimit (R : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => (Mesh.alpha n ⌊(n:ℝ)*R⌋₊ : ℝ)/(n:ℝ)^2)

theorem graphLimit_eq {R : ℝ} (hR : 0 ≤ R) : graphLimit R = M R :=
  (Mesh.exact_area hR).limUnder_eq

theorem jsp000793 {c : Plane} {R : ℝ} {D : Set Plane} (hR : 0 ≤ R)
    (hi : ball c R ⊆ D) (ho : D ⊆ closedBall c R) :
    IsGreatest {a : ℝ | ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      NullMeasurableSet E volume ∧ E ⊆ D ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ k : ℕ, 0 < k → dist x y ≠ (k:ℝ)) ∧
      (volume E).toReal = a} (graphLimit R) := by
  change IsGreatest (LebAreas D) (graphLimit R)
  rw [graphLimit_eq hR,disk_areas hi ho]
  exact ⟨Max.attain hR, fun _ h => le_csSup (bounded R) h⟩

end JSP793
