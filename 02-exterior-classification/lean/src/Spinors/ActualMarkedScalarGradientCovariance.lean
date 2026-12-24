import integration_tod3.SpinActualMarkedDiracVariableScalar

/-! The gradient of a true scalar in two arbitrary written charts
has the true Spin(3) rotation and exactly the same norm, so a
physical cutoff supported in a marked end can be priced there. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

def actualNativeSpinRotationLinear (q : NativeSpinQuaternion) : Tangent→ₗ[ℝ]Tangent where
  toFun := nativeSpinQRotate q
  map_add' v w := by simp only [actual_native_quaternion_rotation_mulVec,Matrix.mulVec_add]
  map_smul' a v := by
    simp only [actual_native_quaternion_rotation_mulVec,Matrix.mulVec_smul,RingHom.id_apply]

theorem actual_c30r_native_spin_rotation_preserves_gradient_square
    (q : NativeSpinQuaternion) (U : nativeSpinQNorm q=1) (v : Tangent) :
    dot (nativeSpinQRotate q v) (nativeSpinQRotate q v)=dot v v := by
  let u : Spin := fun i=>if i=0 then 1 else 0
  have n : sqSpin u=1 := by norm_num [sqSpin,hRe,u]
  have E := congrArg sqSpin (actual_spin_unit_quaternion_intertwines q U v u)
  rw [actual_c30r_spin_quaternion_norm,U,one_mul,paired_clifford_norm,paired_clifford_norm,
    actual_c30r_spin_quaternion_norm,U,one_mul,n,mul_one,mul_one] at E
  exact E.symm

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_scalar_gradient_rotation
    (F : ActualC30RMarkedSpinLift A) (χ : M→ℝ) (χs : SmoothRealScalar A χ)
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    nativeSpinQRotate (F.lift p q x)
      (F.nativeScalarGradient p (fun y=>χ ((A.chart p).symm y)) (A.chart p x))=
      F.nativeScalarGradient q (fun y=>χ ((A.chart q).symm y)) (A.chart q x) := by
  let y := A.chart p x
  let z := A.chart q x
  let f := A.transition p q
  let J := actualNativeSpatialJacobian f y
  let cp := fun w=>χ ((A.chart p).symm w)
  let cq := fun w=>χ ((A.chart q).symm w)
  let P := F.coframe p y
  let Q := F.coframe q z
  let L := F.lift p q x
  let Dp := fun i=>fderiv ℝ cp y (endUnitAxis i)
  let Dq := fun a=>fderiv ℝ cq z (endUnitAxis a)
  let V := fun i=>nativeSpinQRotate L (actualMarkedFrameRow P i)
  have e : f y=z := A.transition_reads hp
  have r : y∈(A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨(A.chart p).map_source hp,?_⟩
    change (A.chart p).symm (A.chart p x)∈(A.chart q).source
    rwa [(A.chart p).left_inv hp]
  have germ : cp=ᶠ[𝓝 y](cq ∘ f) :=
    ((A.spinOverlap p q).isOpen.eventually_mem r).mono (fun w hw=>by
      change χ ((A.chart p).symm w)=χ ((A.chart q).symm (A.chart q ((A.chart p).symm w)))
      rw [(A.chart q).left_inv hw.2])
  have zT : z∈(A.chart q).target := (A.chart q).map_source hq
  have d : DifferentiableAt ℝ cq z :=
    (((χs q) z zT).contDiffAt ((A.chart q).open_target.mem_nhds zT)).differentiableAt (by simp)
  have ff : DifferentiableAt ℝ f y := A.transitionDiff p q x ⟨hp,hq⟩
  have d' : DifferentiableAt ℝ cq (f y) := e.symm ▸ d
  have E (i : Ix3) : Dp i=∑ a,J a i*Dq a := by
    unfold Dp
    rw [germ.fderiv_eq,(d'.hasFDerivAt.comp y ff.hasFDerivAt).fderiv]
    change fderiv ℝ cq (f y) (fderiv ℝ f y (endUnitAxis i))=_
    rw [e,←sum_smul_endUnitAxis (fderiv ℝ f y (endUnitAxis i)),map_sum]
    simp only [map_smul,smul_eq_mul,J,Dq,actualNativeSpatialJacobian,actual_spatial_transfer_axis]
  have R (a : Ix3) : (∑ i,J a i • V i)=actualMarkedFrameRow Q a :=
    actual_native_marked_inverse_frame_rows P Q J L
      (F.coframe_rank_in_own_target p ((A.chart p).map_source hp))
      (F.coframe_rank_in_own_target q zT)
      (F.unit p q x hp hq) (F.physical p q x hp hq) a
  change actualNativeSpinRotationLinear L (∑ i,Dp i • actualMarkedFrameRow P i)=
    ∑ a,Dq a • actualMarkedFrameRow Q a
  rw [map_sum]
  calc
    _=∑ i,∑ a,Dq a • (J a i • V i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,E i,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_smul,mul_comm]
      rfl
    _=∑ a,∑ i,Dq a • (J a i • V i) := Finset.sum_comm
    _=∑ a,Dq a • actualMarkedFrameRow Q a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [←Finset.smul_sum,R a]

theorem actual_marked_scalar_gradient_square_reads_same_actual_chart
    (F : ActualC30RMarkedSpinLift A) (χ : M→ℝ) (χs : SmoothRealScalar A χ)
    {p q x : M} (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    let v := F.nativeScalarGradient p (fun y=>χ ((A.chart p).symm y)) (A.chart p x)
    let w := F.nativeScalarGradient q (fun y=>χ ((A.chart q).symm y)) (A.chart q x)
    dot v v=dot w w := by
  dsimp only
  rw [←F.actual_marked_scalar_gradient_rotation χ χs hp hq]
  exact (actual_c30r_native_spin_rotation_preserves_gradient_square (F.lift p q x) (F.unit p q x hp hq) _).symm

theorem actual_marked_scalar_gradient_reads_chain
    (F : ActualC30RMarkedSpinLift A) (p : M) (S : SpaceModel→ℝ)
    (w : ℝ→ℝ) (x : SpaceModel) (a : ℝ)
    (sd : DifferentiableAt ℝ S x) (wd : HasDerivAt w a (S x)) :
    F.nativeScalarGradient p (w ∘ S) x=a • F.nativeScalarGradient p S x := by
  have eq := (wd.comp_hasFDerivAt x sd.hasFDerivAt).fderiv
  unfold nativeScalarGradient
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq,smul_smul]
  rfl

#print axioms actual_marked_scalar_gradient_rotation
#print axioms actual_marked_scalar_gradient_square_reads_same_actual_chart
#print axioms actual_marked_scalar_gradient_reads_chain
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford
