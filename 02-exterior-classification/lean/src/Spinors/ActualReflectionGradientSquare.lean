import integration_tod3.SpinActualOuterGraphShiftFrame
import integration_tod3.SpinActualSpatialVolumeOverlap
import integration_tod3.SpinActualNativePairedSubtraction

/-! A physical chart isometry, including the orientation-reversing
reflection of the smooth double, preserves the actual scalar
gradient norm. No lift of the reflection to the spinor fibers
is assumed; it acts only on the real norm being pulled back. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7700000

theorem actual_native_scalar_differential_pulls_by_real_jacobian
    (u : SpaceModel→ℝ) (T : SpaceModel→SpaceModel) (x : SpaceModel)
    (tD : DifferentiableAt ℝ T x) (uD : DifferentiableAt ℝ u (T x)) :
    actualNativeScalarAxisDifferential (u ∘ T) x=
      ((actualSpatialTransferMatrix (fderiv ℝ T x)).transpose).mulVec
        (actualNativeScalarAxisDifferential u (T x)) := by
  funext i
  change fderiv ℝ (u ∘ T) x (endUnitAxis i)=_
  rw [(uD.hasFDerivAt.comp x tD.hasFDerivAt).fderiv]
  change fderiv ℝ u (T x) (fderiv ℝ T x (endUnitAxis i))=_
  rw [←sum_smul_endUnitAxis (fderiv ℝ T x (endUnitAxis i)),map_sum]
  simp only [map_smul,smul_eq_mul,actualNativeScalarAxisDifferential,normCutSpatialPartial,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply,actual_spatial_transfer_axis]

theorem actual_native_gradient_square_same_under_physical_isometry
    (h g : SpatialCov2) (T : SpaceModel→SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel)
    (tD : DifferentiableAt ℝ T x) (uD : DifferentiableAt ℝ u (T x))
    (sy : ∀ i j,h x i j=h x j i) (sy' : ∀ i j,g (T x) i j=g (T x) j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (pos' : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g (T x)) v)
    (germ : h x=actualNativeSpatialMetricPull g T x) :
    sq3 (actualNativeFrameD h (u ∘ T) x)=sq3 (actualNativeFrameD g u (T x)) := by
  let C := actualSpinCoframe (h x)
  let D := actualSpinCoframe (g (T x))
  let F := actualSpinFrame (h x)
  let G := actualSpinFrame (g (T x))
  let J := actualSpatialTransferMatrix (fderiv ℝ T x)
  let W := D*J*F
  have CC : C.transpose*C=h x := (actual_spin_coframe_gram_positive _ sy pos).1
  have DD : D.transpose*D=g (T x) := (actual_spin_coframe_gram_positive _ sy' pos').1
  have CF : C*F=1 := (actual_spin_coframe_dual_exact _ sy pos).1
  have GD : G*D=1 := (actual_spin_coframe_dual_exact _ sy' pos').2
  have H : h x=J.transpose*g (T x)*J := germ
  have WW : W.transpose*W=1 := by
    unfold W
    rw [Matrix.transpose_mul,Matrix.transpose_mul]
    calc
      _=F.transpose*(J.transpose*(D.transpose*D)*J)*F := by noncomm_ring
      _=F.transpose*(h x)*F := by rw [DD,←H]
      _=(C*F).transpose*(C*F) := by rw [←CC,Matrix.transpose_mul]; noncomm_ring
      _=_ := by rw [CF,Matrix.transpose_one,Matrix.one_mul]
  have Wd : IsUnit W.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have e := congrArg Matrix.det WW
    rw [Matrix.det_mul,Matrix.det_transpose,h,Matrix.det_one] at e
    norm_num at e
  have WW' : W*W.transpose=1 := by
    have R : W.transpose=W⁻¹ := by
      calc
        _=W.transpose*(W*W⁻¹) := by rw [Matrix.mul_nonsing_inv _ Wd,Matrix.mul_one]
        _=_ := by rw [←Matrix.mul_assoc,WW,Matrix.one_mul]
    rw [R,Matrix.mul_nonsing_inv _ Wd]
  have M : W.transpose*G.transpose=F.transpose*J.transpose := by
    unfold W
    rw [Matrix.transpose_mul,Matrix.transpose_mul]
    calc
      _=F.transpose*J.transpose*(G*D).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
      _=_ := by rw [GD,Matrix.transpose_one,Matrix.mul_one]
  let d := actualNativeScalarAxisDifferential u (T x)
  have L := actual_native_scalar_differential_pulls_by_real_jacobian u T x tD uD
  have gr : actualNativeFrameD h (u ∘ T) x=W.transpose.mulVec (actualNativeFrameD g u (T x)) := by
    change F.transpose.mulVec (actualNativeScalarAxisDifferential (u ∘ T) x)=
      W.transpose.mulVec (G.transpose.mulVec d)
    rw [L,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,M]
  let v := actualNativeFrameD g u (T x)
  rw [gr]
  change dot3 (W.transpose.mulVec v) (W.transpose.mulVec v)=dot3 v v
  rw [SpinEnd.actual_spin_transpose_pairing_mulVec,
    Matrix.mulVec_mulVec,WW',Matrix.one_mulVec]

#print axioms actual_native_scalar_differential_pulls_by_real_jacobian
#print axioms actual_native_gradient_square_same_under_physical_isometry
end
end EMClassification.Tod3.SpinClifford