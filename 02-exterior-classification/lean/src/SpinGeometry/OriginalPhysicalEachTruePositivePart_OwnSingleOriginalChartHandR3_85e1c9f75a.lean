import integration_tod3.SpinActualPhysicalTransitionChain
import integration_tod3.SpinActualSpatialPhysicalDivergence

/-! The positive part of an actual finite crossing determines its
hand without choosing another original chart, frame or physical form.
The reading uses the true transition of the same written metric atlas. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Matrix Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

def actualFiniteCrossingJacobianSign (A : ActualSpatialMetricAtlas X) (p q x : X) : ℝ :=
  if 0 < (actualSpatialJacobian (A.transition p q) (A.chart p x)).det then 1 else -1

theorem actual_finite_crossing_jacobian_sign_is_a_hand
    (A : ActualSpatialMetricAtlas X) (p q x : X) :
    actualFiniteCrossingJacobianSign A p q x=1 ∨ actualFiniteCrossingJacobianSign A p q x= -1 := by
  unfold actualFiniteCrossingJacobianSign
  split <;> simp

theorem actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant
    (A : ActualSpatialMetricAtlas X) (p q x : X)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    let d := (actualSpatialJacobian (A.transition p q) (A.chart p x)).det
    d≠0 ∧ actualFiniteCrossingJacobianSign A p q x*|d|=d := by
  intro d
  have nz : d≠0 := by
    intro e
    have h := congrArg Matrix.det (A.metricTransition p q x ⟨hp,hq⟩)
    change (A.metric p (A.chart p x)).det=
      ((actualSpatialJacobian (A.transition p q) (A.chart p x)).transpose*
        A.metric q (A.transition p q (A.chart p x))*
        actualSpatialJacobian (A.transition p q) (A.chart p x)).det at h
    change (actualSpatialJacobian (A.transition p q) (A.chart p x)).det=0 at e
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,e,zero_mul,zero_mul] at h
    exact (A.metricPositive p _ ((A.chart p).map_source hp)).ne' h
  refine ⟨nz,?_⟩
  change (if 0<d then (1:ℝ) else -1)*|d|=d
  rcases lt_or_gt_of_ne nz with n | v
  · rw [if_neg (not_lt.mpr n.le),abs_of_neg n,neg_one_mul,neg_neg]
  · rw [if_pos v,abs_of_pos v,one_mul]

theorem actual_finite_crossing_jacobian_sign_multiplies_along_three_true_rooms
    (A : ActualSpatialMetricAtlas X) (p q r x : X)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hr : x∈(A.chart r).source) :
    actualFiniteCrossingJacobianSign A p r x=
      actualFiniteCrossingJacobianSign A p q x*actualFiniteCrossingJacobianSign A q r x := by
  let d (a b : X) := (actualSpatialJacobian (A.transition a b) (A.chart a x)).det
  have eq : d p r=d q r*d p q := by
    have e := congrArg Matrix.det (A.transition_derivative_actual_triple hp hq hr)
    simpa only [d,actualSpatialJacobian,Matrix.det_mul] using e
  obtain ⟨n,h⟩ := actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant A p r x hp hr
  obtain ⟨_,h1⟩ := actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant A p q x hp hq
  obtain ⟨_,h2⟩ := actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant A q r x hq hr
  change actualFiniteCrossingJacobianSign A p r x*|d p r|=d p r at h
  change actualFiniteCrossingJacobianSign A p q x*|d p q|=d p q at h1
  change actualFiniteCrossingJacobianSign A q r x*|d q r|=d q r at h2
  have nd : d p r≠0 := n
  apply mul_right_cancel₀ (abs_ne_zero.mpr nd)
  rw [h]
  calc
    d p r = d q r*d p q := eq
    _ = (actualFiniteCrossingJacobianSign A q r x*|d q r|)*
        (actualFiniteCrossingJacobianSign A p q x*|d p q|) := congrArg₂ (·*·) h2.symm h1.symm
    _ = _ := by rw [eq,abs_mul]; ring

theorem actual_finite_crossing_jacobian_sign_is_locally_constant_at_each_true_overlap
    (A : ActualSpatialMetricAtlas X) (p q x : X)
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (sm : ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x)) :
    (actualFiniteCrossingJacobianSign A p q)=ᶠ[𝓝 x]
      (fun _=>actualFiniteCrossingJacobianSign A p q x) := by
  let d (y : X) := (actualSpatialJacobian (A.transition p q) (A.chart p y)).det
  have ca := (A.chart p).continuousOn.continuousAt ((A.chart p).open_source.mem_nhds hp)
  have c : ContinuousAt d x :=
    (actual_spatial_jacobian_det_continuousAt (A.transition p q) (A.chart p x)
      (sm.of_le (by simp))).comp ca
  have n : d x≠0 :=
    (actual_finite_crossing_jacobian_sign_reads_the_same_absolute_determinant A p q x hp hq).1
  rcases lt_or_gt_of_ne n with n | v
  · filter_upwards [c.tendsto.eventually (Iio_mem_nhds n)] with y hy
    change (if 0<d y then (1:ℝ) else -1)=(if 0<d x then (1:ℝ) else -1)
    have h : d y<0 := hy
    rw [if_neg (not_lt.mpr h.le),if_neg (not_lt.mpr n.le)]
  · filter_upwards [c.tendsto.eventually (Ioi_mem_nhds v)] with y hy
    change (if 0<d y then (1:ℝ) else -1)=(if 0<d x then (1:ℝ) else -1)
    have h : 0<d y := hy
    rw [if_pos h,if_pos v]

theorem the_same_nonempty_connected_positive_part_of_each_crossing_has_one_actual_hand
    (A : ActualSpatialMetricAtlas X) (U : Set X)
    (m : U→ℝ) (unit : ∀p,m p=1 ∨ m p= -1)
    (old : ∀p q x : U,x.val∈(A.chart p.val).source→x.val∈(A.chart q.val).source→
      m q=m p*actualFiniteCrossingJacobianSign A p.val q.val x.val)
    (sm : ∀p q x,x∈(A.chart p).source→x∈(A.chart q).source→
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
    (k : X) (ne : ((A.chart k).source∩U).Nonempty)
    (co : IsPreconnected ((A.chart k).source∩U)) :
    ∃ h : ℝ,(h=1 ∨ h= -1) ∧ ∀x q : U,
      x.val∈(A.chart k).source → x.val∈(A.chart q.val).source →
      h=m q*actualFiniteCrossingJacobianSign A q.val k x.val := by
  let S := (A.chart k).source∩U
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp co
  let j (x : S) : U := ⟨x.val,x.property.2⟩
  let v (x : S) : ℝ := m (j x)*actualFiniteCrossingJacobianSign A x.val k x.val
  have read (x : S) (q : U) (hq : x.val∈(A.chart q.val).source) :
      v x=m q*actualFiniteCrossingJacobianSign A q.val k x.val := by
    have e := old q (j x) (j x) hq (A.memSource _)
    have d := actual_finite_crossing_jacobian_sign_multiplies_along_three_true_rooms A q.val x.val k x.val
      hq (A.memSource _) x.property.1
    unfold v
    rw [e,d,mul_assoc]
  have lc : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq v).2 (by
    intro q
    have op : IsOpen (Subtype.val ⁻¹' (A.chart q.val).source : Set S) :=
      (A.chart q.val).open_source.preimage continuous_subtype_val
    have b := op.eventually_mem (show q.val∈(A.chart q.val).source from A.memSource _)
    have h := actual_finite_crossing_jacobian_sign_is_locally_constant_at_each_true_overlap
      A q.val k q.val (A.memSource _) q.property.1 (sm _ _ _ (A.memSource _) q.property.1)
    filter_upwards [b,continuous_subtype_val.continuousAt.tendsto.eventually h] with x nx hx
    rw [read x (j q) nx]
    change actualFiniteCrossingJacobianSign A q.val k x.val=actualFiniteCrossingJacobianSign A q.val k q.val at hx
    rw [hx])
  let f : LocallyConstant S ℝ := ⟨v,lc⟩
  obtain ⟨x,hx⟩ := ne
  let x₀ : S := ⟨x,hx⟩
  refine ⟨v x₀,?_,?_⟩
  · rcases unit (j x₀) with h | h <;>
      rcases actual_finite_crossing_jacobian_sign_is_a_hand A x₀.val k x₀.val with g | g <;>
      unfold v <;> rw [h,g] <;> norm_num
  · intro x q hk hq
    let y : S := ⟨x.val,hk,x.property⟩
    exact (f.apply_eq_of_preconnectedSpace x₀ y).trans (read y q hq)

#print axioms actual_finite_crossing_jacobian_sign_multiplies_along_three_true_rooms
#print axioms actual_finite_crossing_jacobian_sign_is_locally_constant_at_each_true_overlap
#print axioms the_same_nonempty_connected_positive_part_of_each_crossing_has_one_actual_hand
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
