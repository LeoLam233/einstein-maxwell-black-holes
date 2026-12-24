import TOD4_GRAPH_ACTUAL_FACE_METRIC_BLEND_R3
import TOD4_GRAPH_ACTUAL_ODD_VOLUME_INVARIANCE_R3

/-! The signed volume and inverse-metric slots used in the
actual odd graph reflection follow from the same pulled
Lorentz metric. No positivity or absolute volume switch
is substituted for the metric isometry. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open Tod3.ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceMetricDiagonal : Matrix Ix4 Ix4 ℝ :=
  Matrix.diagonal actualGraphFaceMetricSign

theorem actualGraphFaceMetricDiagonal_sq :
    actualGraphFaceMetricDiagonal*actualGraphFaceMetricDiagonal=1 := by
  unfold actualGraphFaceMetricDiagonal
  rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext actualGraphFaceMetricSign_sq)

theorem actualGraphFaceMetricDiagonal_det_sq :
    actualGraphFaceMetricDiagonal.det*actualGraphFaceMetricDiagonal.det=1 := by
  have t := congrArg Matrix.det actualGraphFaceMetricDiagonal_sq
  rwa [Matrix.det_mul,Matrix.det_one] at t

theorem actualGraphFaceMetricDiagonal_conjugate_slot (A : Matrix Ix4 Ix4 ℝ) (i j : Ix4) :
    (actualGraphFaceMetricDiagonal*A*actualGraphFaceMetricDiagonal) i j=
      actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*A i j := by
  simp only [actualGraphFaceMetricDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem actualGraphFaceMetricDiagonal_conjugate_det (A : Matrix Ix4 Ix4 ℝ) :
    (actualGraphFaceMetricDiagonal*A*actualGraphFaceMetricDiagonal).det=A.det := by
  rw [Matrix.det_mul,Matrix.det_mul]
  calc
    _ = (actualGraphFaceMetricDiagonal.det*actualGraphFaceMetricDiagonal.det)*A.det := by ring
    _ = _ := by rw [actualGraphFaceMetricDiagonal_det_sq,one_mul]

theorem actualGraphFaceMetricDiagonal_conjugate_inverse
    (A : Matrix Ix4 Ix4 ℝ) (h : IsUnit A.det) :
    (actualGraphFaceMetricDiagonal*A*actualGraphFaceMetricDiagonal)⁻¹=
      actualGraphFaceMetricDiagonal*A⁻¹*actualGraphFaceMetricDiagonal := by
  let S := actualGraphFaceMetricDiagonal
  let M := S*A*S
  let N := S*A⁻¹*S
  have hM : IsUnit M.det := by
    change IsUnit (S*A*S).det
    rw [actualGraphFaceMetricDiagonal_conjugate_det]
    exact h
  have e : M*N=1 := by
    change (S*A*S)*(S*A⁻¹*S)=1
    calc
      _ = S*A*(S*S)*A⁻¹*S := by noncomm_ring
      _ = S*(A*A⁻¹)*S := by rw [actualGraphFaceMetricDiagonal_sq,Matrix.mul_one]; noncomm_ring
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ h,Matrix.mul_one,actualGraphFaceMetricDiagonal_sq]
  change M⁻¹=N
  calc
    _ = M⁻¹*1 := (Matrix.mul_one _).symm
    _ = M⁻¹*(M*N) := by rw [e]
    _ = (M⁻¹*M)*N := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hM,Matrix.one_mul]

theorem actualGraphFaceJetSpacetime_reflect (J : ActualGraphFullJet) :
    actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J)=
      actualGraphSpacetimeFaceReflect (actualGraphFaceJetSpacetime J) := by
  unfold actualGraphFaceJetSpacetime actualGraphFaceJetReflect actualGraphSpacetimeFaceReflect
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem actualGraphFaceJetLagrangian_same_metric_invariance
    (G : Cov2) (J : ActualGraphFullJet)
    (h : actualGraphFaceMetricPull G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J))=
      G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J)))
    (nd : IsUnit (G (actualGraphFaceJetSpacetime J)).det) :
    actualGraphFaceJetLagrangian G (actualGraphFaceJetReflect J)=actualGraphFaceJetLagrangian G J := by
  let y := actualGraphFaceJetSpacetime J
  let z := actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J)
  let S := actualGraphFaceMetricDiagonal
  have yz : actualGraphSpacetimeFaceReflect z=y := by
    rw [show z=actualGraphSpacetimeFaceReflect y from actualGraphFaceJetSpacetime_reflect J]
    exact actualGraphSpacetimeFaceReflect_involutive y
  have R : G z=S*G y*S := by
    rw [←h]
    ext i j
    rw [actualGraphFaceMetricDiagonal_conjugate_slot]
    unfold actualGraphFaceMetricPull
    rw [yz]
  apply actualGraphFaceJetLagrangian_is_signed_invariant
  · change chartVolumeDensity G z=chartVolumeDensity G y
    unfold chartVolumeDensity
    rw [R,actualGraphFaceMetricDiagonal_conjugate_det]
  · intro i j
    change ((G z)⁻¹) i j=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*((G y)⁻¹) i j
    rw [R,actualGraphFaceMetricDiagonal_conjugate_inverse _ nd,actualGraphFaceMetricDiagonal_conjugate_slot]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceMetricDiagonal_conjugate_slot
#print axioms EMClassification.Tod4.actualGraphFaceMetricDiagonal_conjugate_inverse
#print axioms EMClassification.Tod4.actualGraphFaceJetLagrangian_same_metric_invariance
