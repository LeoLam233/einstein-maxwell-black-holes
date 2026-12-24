import integration_tod3.SpinActualReflectionGradientSquare
import integration_tod3.SpinActualMarkedPolarRayProduction

/-! The reflected half receives the pullback of the original
physical E_+ covector, not a fresh definition with a reversed
cross-product convention. The two measured transport squares
are therefore identical at paired chart points. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8400000

def actualNativeReflectedFrameMap (h g : SpatialCov2) (T : SpaceModel→SpaceModel) (x : SpaceModel) :
    SpinRealMatrix :=
  actualSpinCoframe (g (T x))*actualSpatialTransferMatrix (fderiv ℝ T x)*actualSpinFrame (h x)

theorem actual_native_reflection_gradient_and_same_transport_pair
    (h g : SpatialCov2) (T : SpaceModel→SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel)
    (tD : DifferentiableAt ℝ T x) (uD : DifferentiableAt ℝ u (T x))
    (sy : ∀ i j,h x i j=h x j i) (sy' : ∀ i j,g (T x) i j=g (T x) j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (pos' : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g (T x)) v)
    (germ : h x=actualNativeSpatialMetricPull g T x) :
    let W := actualNativeReflectedFrameMap h g T x
    (W*W.transpose=1) ∧
    actualNativeFrameD h (u ∘ T) x=W.transpose.mulVec (actualNativeFrameD g u (T x)) ∧
    ∀ E : Tangent,
      sq3 ((2:ℝ) • actualNativeFrameD h (u ∘ T) x-u (T x) • W.transpose.mulVec E)=
        sq3 ((2:ℝ) • actualNativeFrameD g u (T x)-u (T x) • E) := by
  intro W
  let C := actualSpinCoframe (h x)
  let D := actualSpinCoframe (g (T x))
  let F := actualSpinFrame (h x)
  let G := actualSpinFrame (g (T x))
  let J := actualSpatialTransferMatrix (fderiv ℝ T x)
  have CC : C.transpose*C=h x := (actual_spin_coframe_gram_positive _ sy pos).1
  have DD : D.transpose*D=g (T x) := (actual_spin_coframe_gram_positive _ sy' pos').1
  have CF : C*F=1 := (actual_spin_coframe_dual_exact _ sy pos).1
  have GD : G*D=1 := (actual_spin_coframe_dual_exact _ sy' pos').2
  have H : h x=J.transpose*g (T x)*J := germ
  have WW : W.transpose*W=1 := by
    change (D*J*F).transpose*(D*J*F)=1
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
    change (D*J*F).transpose*G.transpose=F.transpose*J.transpose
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
  refine ⟨WW',gr,fun E=>?_⟩
  let v := actualNativeFrameD g u (T x)
  rw [gr]
  rw [←Matrix.mulVec_smul,←Matrix.mulVec_smul,←Matrix.mulVec_sub]
  let z := (2:ℝ) • v-u (T x) • E
  change dot3 (W.transpose.mulVec z) (W.transpose.mulVec z)=dot3 z z
  rw [SpinEnd.actual_spin_transpose_pairing_mulVec,
    Matrix.mulVec_mulVec,WW',Matrix.one_mulVec]

theorem actual_reflected_native_electric_matches_same_real_ray
    (h g : SpatialCov2) (T : SpaceModel→SpaceModel) (x w : SpaceModel) (E : SpaceModel→Tangent)
    (sy : ∀ i j,h x i j=h x j i) (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (q : SpaceModel→Tangent)
    (read : q x=(actualNativeReflectedFrameMap h g T x).transpose.mulVec (E (T x))) :
    actualNativeElectricCoefficient g E (T x) (fderiv ℝ T x w)=
      actualNativeElectricCoefficient h q x w := by
  let C := actualSpinCoframe (h x)
  let D := actualSpinCoframe (g (T x))
  let J := actualSpatialTransferMatrix (fderiv ℝ T x)
  let F := actualSpinFrame (h x)
  let W := actualNativeReflectedFrameMap h g T x
  have FC : F*C=1 := (actual_spin_coframe_dual_exact _ sy pos).2
  have A : W*C=D*J := by
    change D*J*F*C=D*J
    rw [Matrix.mul_assoc _ F C,FC,Matrix.mul_one]
  have B : (fderiv ℝ T x w).ofLp=J.mulVec w.ofLp :=
    (actual_spatial_transfer_vector (fderiv ℝ T x) w).symm
  rw [SpinEnd.actual_spin_native_electric_reads_moving_vector,
    SpinEnd.actual_spin_native_electric_reads_moving_vector,read,B]
  change 2*dot3 (E (T x)) (D.mulVec (J.mulVec w.ofLp))=
    2*dot3 (W.transpose.mulVec (E (T x))) (C.mulVec w.ofLp)
  have eq : dot3 (W.transpose.mulVec (E (T x))) (C.mulVec w.ofLp)=
      dot3 (E (T x)) (W.mulVec (C.mulVec w.ofLp)) := by
    rw [SpinEnd.actual_spin_transpose_pairing_mulVec]
  rw [eq]
  have L : D.mulVec (J.mulVec w.ofLp)=(D*J).mulVec w.ofLp :=
    Matrix.mulVec_mulVec _ _ _
  have R : W.mulVec (C.mulVec w.ofLp)=(W*C).mulVec w.ofLp :=
    Matrix.mulVec_mulVec _ _ _
  rw [L,R,A]

#print axioms actual_native_reflection_gradient_and_same_transport_pair
#print axioms actual_reflected_native_electric_matches_same_real_ray
end
end EMClassification.Tod3.SpinClifford