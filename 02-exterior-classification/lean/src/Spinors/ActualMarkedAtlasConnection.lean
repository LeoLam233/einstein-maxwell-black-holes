import integration_tod3.SpinActualMarkedFrameGauge
import integration_tod3.SpinActualQuaternionActionAxis

/-! The actual marked coframe and the actual lifted quaternion
come from one registered physical atlas. The reconstructed
change of spin connection is valid in every written source,
including a coordinate chart of opposite handedness. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def frameGamma (F : ActualC30RMarkedSpinLift A) (p : M) (i : Ix3) (y : SpaceModel) :
    SpinRealMatrix := actualNativeMarkedFrameConnection (A.metric p) (F.coframe p) i y

def writtenLift (F : ActualC30RMarkedSpinLift A) (p q : M) (y : SpaceModel) : NativeSpinQuaternion :=
  F.lift p q ((A.chart p).symm y)

theorem coframe_rank_in_own_target (F : ActualC30RMarkedSpinLift A)
    (p : M) {y : SpaceModel} (hy : y∈(A.chart p).target) :
    IsUnit (F.coframe p y).det := by
  apply isUnit_iff_ne_zero.mpr
  intro e
  have D := congrArg Matrix.det (F.coframeMetric p y hy)
  rw [Matrix.det_mul,Matrix.det_transpose,e,zero_mul] at D
  exact (A.metricPositive p y hy).ne' D.symm

theorem frameGamma_is_skew (F : ActualC30RMarkedSpinLift A)
    (p : M) {y : SpaceModel} (hy : y∈(A.chart p).target) (i : Ix3) :
    (F.frameGamma p i y).transpose+F.frameGamma p i y=0 := by
  have near : ∀ᶠ w in 𝓝 y,w∈(A.chart p).target := (A.chart p).open_target.mem_nhds hy
  exact actual_native_marked_frame_connection_is_skew (A.metric p) (F.coframe p) y i
    (isUnit_iff_ne_zero.mpr (A.metricPositive p y hy).ne') (F.coframe_rank_in_own_target p hy)
    (fun a b=>((F.coframeSmooth p a b y hy).contDiffAt near).differentiableAt (by simp))
    (near.mono (F.coframeMetric p))

theorem own_overlap_lift_germ (F : ActualC30RMarkedSpinLift A)
    {p q : M} {y : SpaceModel} (hy : y∈(A.spinOverlap p q : Set SpaceModel)) :
    DifferentiableAt ℝ (fun w=>(F.writtenLift p q w).1) y ∧
      (∀ a,DifferentiableAt ℝ (fun w=>(F.writtenLift p q w).2 a) y) ∧
      ∀ᶠ w in 𝓝 y,nativeSpinQNorm (F.writtenLift p q w)=1 := by
  have near : ∀ᶠ w in 𝓝 y,w∈(A.spinOverlap p q : Set SpaceModel) :=
    (A.spinOverlap p q).isOpen.mem_nhds hy
  exact ⟨((F.smoothScalar p q y hy).contDiffAt near).differentiableAt (by simp),
    fun a=>((F.smoothVector p q a y hy).contDiffAt near).differentiableAt (by simp),
      near.mono (fun w hw=>F.unit p q ((A.chart p).symm w) ((A.chart p).map_target hw.1) hw.2)⟩

theorem overlap_rotation_derivative_is_same_frame_connection
    (F : ActualC30RMarkedSpinLift A) {p q x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k)) (i : Ix3) :
    let z := A.chart p x
    let f := A.transition p q
    let J := actualNativeSpatialJacobian f z
    let R := fun y=>nativeSpinQMatrix (F.writtenLift p q y)
    actualNativeSpinPartialMatrix R i z=R z*F.frameGamma p i z-
      (∑ a,J a i • F.frameGamma q a (f z))*R z := by
  let z := A.chart p x
  let f := A.transition p q
  let J := actualNativeSpatialJacobian f
  let R := fun y=>nativeSpinQMatrix (F.writtenLift p q y)
  have hpT := (A.chart p).map_source hp
  have hqT := (A.chart q).map_source hq
  have hqz : f z=A.chart q x := A.transition_reads hp
  have hqU : f z∈(A.chart q).target := hqz.symm ▸ hqT
  have zP : z∈(A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨hpT,?_⟩
    change (A.chart p).symm (A.chart p x)∈(A.chart q).source
    rwa [(A.chart p).left_inv hp]
  have near : ∀ᶠ y in 𝓝 z,y∈(A.spinOverlap p q : Set SpaceModel) :=
    (A.spinOverlap p q).isOpen.mem_nhds zP
  have joint : (fun y=>F.coframe q (f y)*J y)=ᶠ[𝓝 z](fun y=>R y*F.coframe p y) := near.mono (fun y hy=>by
    have e := F.physical p q ((A.chart p).symm y) ((A.chart p).map_target hy.1) hy.2
    rw [(A.chart p).right_inv hy.1] at e
    exact e)
  have jr : IsUnit (J z).det := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    have E := congrArg Matrix.det (A.metricTransition p q x ⟨hp,hq⟩)
    change (A.metric p z).det=((J z).transpose*A.metric q (f z)*J z).det at E
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,e,zero_mul,mul_zero] at E
    exact (A.metricPositive p z hpT).ne' E
  have sym (s : M) (y : SpaceModel) (hy : y∈(A.chart s).target) :
      (A.metric s y).transpose=A.metric s y := by
    rw [←F.coframeMetric s y hy,Matrix.transpose_mul,Matrix.transpose_transpose]
  obtain ⟨q0,qv,_⟩ := F.own_overlap_lift_germ zP
  have T := actual_native_marked_frame_overlap_transport (A.metric p) (A.metric q)
    (F.coframe p) (F.coframe q) R f z i (((smooth p q z zP).contDiffAt near).of_le (by simp)) jr
    (F.coframe_rank_in_own_target p hpT) (F.coframe_rank_in_own_target q hqU)
    (fun a b=>((F.coframeSmooth p a b z hpT).contDiffAt ((A.chart p).open_target.mem_nhds hpT)).differentiableAt (by simp))
    (fun a b=>((F.coframeSmooth q a b (f z) hqU).contDiffAt ((A.chart q).open_target.mem_nhds hqU)).differentiableAt (by simp))
    (actual_native_spin_quaternion_matrix_diff (F.writtenLift p q) z q0 qv) joint
    (A.actual_same_atlas_spatial_Christoffel hp hq smooth sym i)
  change actualNativeSpinPartialMatrix R i z=R z*F.frameGamma p i z-
      (∑ a,J z a i • F.frameGamma q a (f z))*R z
  change (∑ a,J z a i • F.frameGamma q a (f z))*R z=
    R z*F.frameGamma p i z-actualNativeSpinPartialMatrix R i z at T
  rw [T]
  abel

def frameSpinCov (F : ActualC30RMarkedSpinLift A) (p : M) (i : Ix3)
    (u : SpaceModel→Spin) (y : SpaceModel) : Spin :=
  actualNativeSpinPartial i u y+
    writtenSpinConnection (actualSpinSkewCoefficients (F.frameGamma p i y)) (u y)

theorem actual_same_marked_spin_covariant_derivative_along_change
    (F : ActualC30RMarkedSpinLift A) {p q x : M}
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (u : SpaceModel→Spin) (du : ∀ a,DifferentiableAt ℝ (fun y=>u y a) (A.chart p x)) (i : Ix3) :
    let z := A.chart p x
    let f := A.transition p q
    let L := F.writtenLift p q
    let T := ∑ a,actualNativeSpatialJacobian f z a i • F.frameGamma q a (f z)
    actualNativeSpinPartial i (fun y=>nativeSpinQAction (L y) (u y)) z+
      writtenSpinConnection (actualSpinSkewCoefficients T) (nativeSpinQAction (L z) (u z))=
      nativeSpinQAction (L z) (F.frameSpinCov p i u z) := by
  let z := A.chart p x
  let f := A.transition p q
  let L := F.writtenLift p q
  let T := ∑ a,actualNativeSpatialJacobian f z a i • F.frameGamma q a (f z)
  have P : z∈(A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨(A.chart p).map_source hp,?_⟩
    change (A.chart p).symm (A.chart p x)∈(A.chart q).source
    rwa [(A.chart p).left_inv hp]
  have qT : f z∈(A.chart q).target := by
    rw [show f z=A.chart q x from A.transition_reads hp]
    exact (A.chart q).map_source hq
  have sk : T.transpose+T=0 := by
    unfold T
    simp only [Matrix.transpose_sum,Matrix.transpose_smul,←Finset.sum_add_distrib,←smul_add,
      F.frameGamma_is_skew q qT,smul_zero,Finset.sum_const_zero]
  obtain ⟨L0,Lv,U⟩ := F.own_overlap_lift_germ P
  refine actual_native_spin_axis_covariant_lift_same_connection L u z i L0 Lv du U
    (actualSpinSkewCoefficients (F.frameGamma p i z)) (actualSpinSkewCoefficients T) ?_
  rw [actual_native_rotation_connection_matrix_reads_skew _ (F.frameGamma_is_skew p P.1 i),
    actual_native_rotation_connection_matrix_reads_skew T sk]
  exact F.overlap_rotation_derivative_is_same_frame_connection hp hq smooth i

#print axioms frameGamma_is_skew
#print axioms overlap_rotation_derivative_is_same_frame_connection
#print axioms actual_same_marked_spin_covariant_derivative_along_change
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford