import JSP793.Smoothing
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
noncomputable section
namespace JSP793.Max
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {R : ℝ} {f : Fn} {u : ℕ → Fn}

def posSet (g : Fn) := {x | 0 < g x}

lemma avg_sub (v : ℝ → Plane) (hv : Measurable v) {g : Fn}
    (hg : UnitFn g) (hf : UnitFn f) (x : Plane) :
    avg v (g - f) x = avg v g x - avg v f x := by
  have hi {a : Fn} (ha : UnitFn a) : Integrable (fun s => a (x + v s)) σ :=
    (MemLp.of_bound (p:=1) (ha.meas.comp (measurable_const.add hv)).aestronglyMeasurable
     1 (Eventually.of_forall fun _ => ha.bd _)).integrable le_rfl
  exact integral_sub (hi hg) (hi hf)

lemma arc_zero_avg (hu : UnitFn f) (ha : Avoids (posSet f)) {k : ℕ} (hk : 0 < k)
    {w : Plane} (hw : ‖w‖ = (k:ℝ)) (x : Plane) (hx : 0 < f x) :
    avg (arc w) f x = 0 := by
  unfold avg
  rw [← integral_zero ℝ ℝ (μ:=σ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet seg from measurableSet_Ioo)] with t ht
  change f (x + arc w t) = 0
  have hd : dist x (x + arc w t) = (k:ℝ) := by
    rw [dist_self_add_right,arc_len w ht,hw]
  exact le_antisymm (le_of_not_gt fun hp =>
    ha x hx _ hp (by intro h; rw [← h,dist_self] at hd; exact (Nat.cast_ne_zero.mpr hk.ne') hd.symm)
      k hk hd) (hu.pos _)

lemma no_overlap (hu : ∀ n, OnDisk R (u n)) (ha : ∀ n, Avoids (posSet (u n)))
    (hf : OnDisk R f) (ht : Weak R u f)
    {k : ℕ} (hk : 0 < k) {w : Plane} (hw : ‖w‖ = (k:ℝ)) :
    ∀ᵐ t ∂σ, ∀ᵐ x ∂(volume : Measure Plane), ¬ (0 < f x ∧ 0 < f (x + arc w t)) := by
  let v := arc w
  have hv : Measurable v := (arc_cont w).measurable
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (hw ▸ (by positivity : (k:ℝ) ≠ 0))
  let g : Fn := fun x => avg v f x * avg v f x
  have gm : Measurable g := (avg_m hv hf.meas).mul (avg_m hv hf.meas)
  have gb (x) : ‖g x‖ ≤ 4 := by
    unfold g; rw [norm_mul]; nlinarith [avg_b hf.bd v x,norm_nonneg (avg v f x)]
  have gp (x) : 0 ≤ g x := mul_self_nonneg _
  have hl := ht g (MemLp.of_bound gm.aestronglyMeasurable 4 (Eventually.of_forall gb))
  have hl' := smooth_limit hu hf ht hn
  have hz : (∫ x, f x * g x ∂diskμ R) = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto hl hl' (Eventually.of_forall ?_))
      (integral_nonneg fun x => mul_nonneg (hf.pos x) (gp x))
    intro n
    let d := u n - f
    have dm : Measurable d := (hu n).meas.sub hf.meas
    have hi : Integrable (avg v d) :=
      (avg_int hv dm ((hu n).intV.sub hf.intV)).integral_prod_left
    have db (x) : ‖d x‖ ≤ 1 := by
      change ‖u n x - f x‖ ≤ 1
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [(hu n).le x,(hu n).pos x,hf.le x,hf.pos x]
    have hi' := hi.mul_bdd (avg_m hv dm).aestronglyMeasurable (Eventually.of_forall (avg_b db v))
    refine le_trans ?_ (setIntegral_le_integral (s:=dom R) hi'
      (Eventually.of_forall fun x => mul_self_nonneg _))
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg ((hu n).pos x) (gp x))
      hi'.integrableOn
    refine Eventually.of_forall fun x => ?_
    change u n x * g x ≤ avg v (u n - f) x * avg v (u n - f) x
    rcases ((hu n).pos x).eq_or_lt with he|he
    · rw [← he,zero_mul]; exact mul_self_nonneg _
    · rw [avg_sub v hv (hu n).toUnitFn hf.toUnitFn,arc_zero_avg (hu n).toUnitFn (ha n) hk hw x he,
        zero_sub,neg_mul_neg]
      exact mul_le_of_le_one_left (gp x) ((hu n).le x)
  have hz' : ∀ᵐ x ∂diskμ R, f x * g x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => mul_nonneg (hf.pos x) (gp x))
      (hf.toUnitFn.int.mul_bdd gm.aestronglyMeasurable (Eventually.of_forall gb))).mp hz
  have hm : Measurable (fun p : Plane × ℝ => f (p.1 + v p.2)) :=
    hf.meas.comp (measurable_fst.add (hv.comp measurable_snd))
  apply (Measure.ae_ae_comm (p:=fun x t => ¬ (0 < f x ∧ 0 < f (x + v t)))
    ((measurableSet_lt measurable_const (hf.meas.comp measurable_fst)).inter
      (measurableSet_lt measurable_const hm)).compl).mp
  filter_upwards [(ae_restrict_iff' (show MeasurableSet (dom R) from measurableSet_ball)).mp hz'] with x hx
  by_cases hp : 0 < f x
  · have hx' : x ∈ dom R := by by_contra h; exact hp.ne' (hf.off x h)
    have ha' : avg v f x = 0 := by
      have hh := (mul_eq_zero.mp (hx hx')).resolve_left hp.ne'
      exact mul_self_eq_zero.mp hh
    have hi : Integrable (fun s => f (x + v s)) σ :=
      (MemLp.of_bound (p:=1) (hf.meas.comp (measurable_const.add hv)).aestronglyMeasurable 1
       (Eventually.of_forall fun _ => hf.bd _)).integrable le_rfl
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => hf.pos _) hi).mp ha'] with t ht
    exact fun h => h.2.ne' ht
  · exact Eventually.of_forall fun _ h => hp h.1
