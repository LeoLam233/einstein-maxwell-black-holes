import integration_tod3.SpinActualTheSameDoubledMetricRegistersTheTrueDisjointSphericalRoomsOnlyOnTheirSeamAndKeepsBothOldNativeHalves
import integration_tod3.SpinActualTheSeparatePhysicalAnnularCoordinateCarriesTheSameMetricAndOrientationInEveryNativeStar

/-! A true annular chart needs only smooth changes to and from the
existing doubled charts. Its Gram is the physical old metric in the
old chart at the same point, pulled back by the actual Jacobian.
It equals the pullback through every other old chart, so keeping a
fixed old chart near a point gives all derivatives, with no smooth
choice of old-chart index and no new Gram field to prescribe. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter Topology Matrix Tod4 SpinClifford SpinObstruction
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M I : Type*} [TopologicalSpace M]

def actualSpinOriginalGramInNewCrossingCoordinates (A : ActualSpatialMetricAtlas M)
    (e : OpenPartialHomeomorph M SpaceModel) (y : SpaceModel) : SpinRealMatrix :=
  actualNativeSpatialMetricPull (A.metric (e.symm y)) (A.chart (e.symm y) ∘ e.symm) y

theorem actual_spin_the_only_Gram_of_the_extra_true_crossing_chart_is_the_same_existing_physical_metric_in_every_old_room
    (A : ActualSpatialMetricAtlas M) (e : OpenPartialHomeomorph M SpaceModel)
    (old : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (read : ∀ p x,x∈e.source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (A.chart p ∘ e.symm) (e x))
    (p x : M) (he : x∈e.source) (hp : x∈(A.chart p).source) :
    actualSpinOriginalGramInNewCrossingCoordinates A e (e x)=
      actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ e.symm) (e x) := by
  have stem : A.chart x x∈(A.spinOverlap x p : Set SpaceModel) := by
    refine ⟨(A.chart x).map_source (A.memSource x),?_⟩
    change (A.chart x).symm (A.chart x x)∈(A.chart p).source
    rwa [(A.chart x).left_inv (A.memSource x)]
  have d : ContDiffAt ℝ ∞ (A.chart p ∘ (A.chart x).symm) (A.chart x x) :=
    (old x p _ stem).contDiffAt ((A.spinOverlap x p).isOpen.mem_nhds stem)
  have exactOwn : actualSpinOriginalGramInNewCrossingCoordinates A e (e x)=
      actualNativeSpatialMetricPull (A.metric x) (A.chart x ∘ e.symm) (e x) := by
    unfold actualSpinOriginalGramInNewCrossingCoordinates
    rw [e.left_inv he]
  exact (actual_spin_two_genuine_registered_physical_charts_are_compatible_using_the_old_metric_room_at_their_same_overlap_event
    A e (A.chart p) (actualSpinOriginalGramInNewCrossingCoordinates A e) (A.metric p) x he hp
      (read x x he (A.memSource x)) d exactOwn (A.metricTransition x p x ⟨A.memSource x,hp⟩)).2

theorem actual_spin_any_genuine_smooth_extra_coordinate_automatically_gets_its_own_old_doubled_Gram_all_jets_and_both_metric_changes
    (A : ActualSpatialMetricAtlas M) (e : I→OpenPartialHomeomorph M SpaceModel)
    (old : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (toOld : ∀ i p x,x∈(e i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (A.chart p ∘ (e i).symm) (e i x))
    (fromOld : ∀ i p x,x∈(e i).source → x∈(A.chart p).source →
      ContDiffAt ℝ ∞ (e i ∘ (A.chart p).symm) (A.chart p x)) :
    ∃ R : ActualExtraPhysicalMetricRooms A I, R.chart=e ∧
      ∀ i, R.metric i=actualSpinOriginalGramInNewCrossingCoordinates A (e i) := by
  let H := fun i => actualSpinOriginalGramInNewCrossingCoordinates A (e i)
  have read (i : I) (p x : M) (hx : x∈(e i).source) (hp : x∈(A.chart p).source) :
      H i (e i x) = actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ (e i).symm) (e i x) :=
    actual_spin_the_only_Gram_of_the_extra_true_crossing_chart_is_the_same_existing_physical_metric_in_every_old_room
      A (e i) old (toOld i) p x hx hp
  have inv (i : I) (p x : M) (hx : x∈(e i).source) (hp : x∈(A.chart p).source) :
      let L := actualSpinAnnularDerivative (e i) (A.chart p) (e i x)
      let M₀ := actualSpinAnnularDerivative (A.chart p) (e i) (A.chart p x)
      L*M₀=1 :=
    (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
      (e i) (A.chart p) x hx hp ((toOld i p x hx hp).differentiableAt (by simp))
      ((fromOld i p x hx hp).differentiableAt (by simp))).2
  have reverse (i : I) (p x : M) (hx : x∈(e i).source) (hp : x∈(A.chart p).source) :
      A.metric p (A.chart p x)=actualNativeSpatialMetricPull (H i) (e i ∘ (A.chart p).symm) (A.chart p x) := by
    let L := actualSpinAnnularDerivative (e i) (A.chart p) (e i x)
    let M₀ := actualSpinAnnularDerivative (A.chart p) (e i) (A.chart p x)
    have D := inv i p x hx hp
    have eq : H i (e i x)=L.transpose*A.metric p (A.chart p x)*L := by
      have h := read i p x hx hp
      unfold actualNativeSpatialMetricPull at h
      change _ = L.transpose*A.metric p (A.chart p ((e i).symm (e i x)))*L at h
      rwa [(e i).left_inv hx] at h
    symm
    unfold actualNativeSpatialMetricPull
    change M₀.transpose*H i (e i ((A.chart p).symm (A.chart p x)))*M₀=A.metric p (A.chart p x)
    rw [(A.chart p).left_inv hp,eq]
    calc
      _=(L*M₀).transpose*A.metric p (A.chart p x)*(L*M₀) := by rw [Matrix.transpose_mul]; noncomm_ring
      _=_ := by rw [show L*M₀=1 from D,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  have positive (i : I) (y : SpaceModel) (hy : y∈(e i).target) : 0<(H i y).det := by
    let x := (e i).symm y
    have hx : x∈(e i).source := (e i).map_target hy
    have hxy : e i x=y := (e i).right_inv hy
    let L := actualSpinAnnularDerivative (e i) (A.chart x) (e i x)
    let M₀ := actualSpinAnnularDerivative (A.chart x) (e i) (A.chart x x)
    have lm : L*M₀=1 := inv i x x hx (A.memSource x)
    have nz : L.det≠0 := by
      intro h
      have e₀ := congrArg Matrix.det lm
      rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at e₀
      exact zero_ne_one e₀
    rw [←hxy,read i x x hx (A.memSource x)]
    change 0<(L.transpose*A.metric x (A.chart x ((e i).symm (e i x)))*L).det
    rw [(e i).left_inv hx,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    have d : 0<(A.metric x (A.chart x x)).det := A.metricPositive x _ ((A.chart x).map_source (A.memSource x))
    rw [mul_right_comm]
    exact mul_pos (mul_self_pos.mpr nz) d
  have smooth (i : I) (a b : Ix3) : ContDiffOn ℝ ∞ (fun y => H i y a b) (e i).target := by
    intro y hy
    let p := (e i).symm y
    let U := actualSpinAnnularChartOverlap (e i) (A.chart p)
    have yu : y∈(U:Set SpaceModel) := ⟨hy,A.memSource p⟩
    let g := actualSpinAnnularForward (e i) (A.chart p)
    let D := actualSpinAnnularDerivative (e i) (A.chart p)
    have dc : ContDiffOn ℝ ∞ g U := by
      intro v hv
      let x := (e i).symm v
      have hit := toOld i p x ((e i).map_target hv.1) hv.2
      rw [show e i x=v from (e i).right_inv hv.1] at hit
      exact hit.contDiffWithinAt
    have dj (c d : Ix3) : ContDiffOn ℝ ∞ (fun w => D w c d) U :=
      actual_spin_the_real_annular_derivative_is_smooth_on_its_entire_true_native_domain (e i) (A.chart p) dc c d
    have ga (c d : Ix3) : ContDiffOn ℝ ∞ (fun w => A.metric p (g w) c d) U := by
      exact (A.metricSmooth p c d).comp dc (fun w hw => (A.chart p).map_source hw.2)
    have W : ContDiffOn ℝ ∞ (fun v => (actualNativeSpatialMetricPull (A.metric p) g v) a b) U := by
      change ContDiffOn ℝ ∞ (fun v => ((D v).transpose * A.metric p (g v) * D v) a b) U
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      exact ContDiffOn.sum (fun c _ => (ContDiffOn.sum (fun d _ => (dj d a).mul (ga d c))).mul (dj c b))
    have eq : (fun v => H i v a b) =ᶠ[𝓝 y] fun v => (actualNativeSpatialMetricPull (A.metric p) g v) a b := by
      filter_upwards [U.isOpen.eventually_mem yu] with v hv
      let x := (e i).symm v
      have E := read i p x ((e i).map_target hv.1) hv.2
      rw [show e i x=v from (e i).right_inv hv.1] at E
      exact congrFun (congrFun E a) b
    exact ((W y yu).contDiffAt (U.isOpen.mem_nhds yu) |>.congr_of_eventuallyEq eq).contDiffWithinAt
  let R : ActualExtraPhysicalMetricRooms A I :=
    { chart := e
      metric := H
      positive := positive
      smooth := smooth
      toOld := toOld
      fromOld := fromOld
      metricToOld := read
      metricFromOld := reverse }
  exact ⟨R,rfl,fun _=>rfl⟩

theorem actual_spin_the_single_native_positive_definite_metric_remains_symmetric_and_strictly_positive_in_every_new_genuine_crossing_coordinate
    {A : ActualSpatialMetricAtlas M} (R : ActualExtraPhysicalMetricRooms A I)
    (sym : ∀ p y,y∈(A.chart p).target → (A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target → ∀ v : Tangent, v≠0 → 0<spinPhysicalQuadratic (A.metric p y) v) :
    ∀ i y,y∈(R.chart i).target → (R.metric i y).transpose=R.metric i y ∧
      ∀ v : Tangent, v≠0 → 0<spinPhysicalQuadratic (R.metric i y) v := by
  intro i y hy
  let e := R.chart i
  let p := e.symm y
  have pe : p∈e.source := e.map_target hy
  have ep : e p=y := e.right_inv hy
  let L := actualSpinAnnularDerivative e (A.chart p) (e p)
  let M₀ := actualSpinAnnularDerivative (A.chart p) e (A.chart p p)
  have invProduct : L*M₀=1 := (actual_spin_the_two_real_annular_reading_directions_have_mutually_inverse_jacobians
    e (A.chart p) p pe (A.memSource p) ((R.toOld i p p pe (A.memSource p)).differentiableAt (by simp))
      ((R.fromOld i p p pe (A.memSource p)).differentiableAt (by simp))).2
  have ldet : IsUnit L.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have r := congrArg Matrix.det invProduct
    rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at r
    exact zero_ne_one r
  have eq : R.metric i y=L.transpose*A.metric p (A.chart p p)*L := by
    rw [←ep,R.metricToOld i p p pe (A.memSource p)]
    unfold actualNativeSpatialMetricPull
    change L.transpose*A.metric p (A.chart p (e.symm (e p)))*L=_
    rw [e.left_inv pe]
  have S := sym p _ ((A.chart p).map_source (A.memSource p))
  rw [eq]
  refine ⟨?_,actual_spatial_metric_pull_positive _ L ldet (pos p _ ((A.chart p).map_source (A.memSource p)))⟩
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,S]
  noncomm_ring

#print axioms actual_spin_the_only_Gram_of_the_extra_true_crossing_chart_is_the_same_existing_physical_metric_in_every_old_room
#print axioms actual_spin_any_genuine_smooth_extra_coordinate_automatically_gets_its_own_old_doubled_Gram_all_jets_and_both_metric_changes
#print axioms actual_spin_the_single_native_positive_definite_metric_remains_symmetric_and_strictly_positive_in_every_new_genuine_crossing_coordinate
#print axioms actual_spin_the_single_native_positive_definite_metric_remains_symmetric_and_strictly_positive_in_every_new_genuine_crossing_coordinate
end
end EMClassification.Tod3.SpinEnd
