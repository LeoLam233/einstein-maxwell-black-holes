import TOD4_CORNER_ACTUAL_S1_SIGNED_PIOLA_ATLAS_COMPAT_R3
import integration_tod3.RestActualSpatialGlobalCompactStokes

/-! Use the same smooth spatial metric atlas to convert the signed
pullback current to a true vector, and the signed three-form to a
true scalar. The writing of the possibly critical projection may
change, but the resulting vector and scalar are intrinsic. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

def actualOriginalSignedPiolaVector (h : SpatialCov2) (P : SpaceModel→SpaceModel)
    (J : SpaceModel→Tangent) (x : SpaceModel) : SpaceModel :=
  WithLp.toLp 2 ((actualHorizontalChartDensity h x)⁻¹ • actualSpatialPiolaDensity P J x)

def actualOriginalSignedPiolaScalar (h : SpatialCov2) (P : SpaceModel→SpaceModel)
    (f : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  (actualSpatialJacobian P x).det * f (P x) / actualHorizontalChartDensity h x

theorem actualOriginalProjection_oriented_metric_source_density
    (h : SpatialCov2) (Q : SpaceModel→SpaceModel) (x : SpaceModel)
    (H : 0 ≤ (h (Q x)).det) (S : 0<(actualSpatialJacobian Q x).det) :
    actualHorizontalChartDensity (actualNativeSpatialMetricPull h Q) x=
      (actualSpatialJacobian Q x).det * actualHorizontalChartDensity h (Q x) := by
  have E := actual_native_spatial_same_volume_density h Q x H
  rw [show (fderiv ℝ Q x).det=(actualSpatialJacobian Q x).det from
    (actual_spatial_transfer_det _).symm,abs_of_pos S] at E
  exact E

theorem actualOriginalProjection_same_native_signed_scalar_in_oriented_rechart
    (h : SpatialCov2) (P Q : SpaceModel→SpaceModel) (f : SpaceModel→ℝ) (x : SpaceModel)
    (dP : DifferentiableAt ℝ P (Q x)) (dQ : DifferentiableAt ℝ Q x)
    (H : 0 < (h (Q x)).det) (S : 0<(actualSpatialJacobian Q x).det) :
    actualOriginalSignedPiolaScalar (actualNativeSpatialMetricPull h Q) (P ∘ Q) f x=
      actualOriginalSignedPiolaScalar h P f (Q x) := by
  unfold actualOriginalSignedPiolaScalar
  rw [actualOriginalProjection_actual_signed_spatial_transition_jacobian_chain P Q x dP dQ,
    Matrix.det_mul,actualOriginalProjection_oriented_metric_source_density h Q x H.le S]
  have H0 : actualHorizontalChartDensity h (Q x) ≠0 :=
    (Real.sqrt_pos.2 H).ne'
  simp only [Function.comp_apply]
  field_simp [S.ne',H0]

theorem actualOriginalProjection_same_native_signed_vector_in_oriented_rechart
    (h : SpatialCov2) (P Q : SpaceModel→SpaceModel) (J : SpaceModel→Tangent) (x : SpaceModel)
    (dP : DifferentiableAt ℝ P (Q x)) (dQ : DifferentiableAt ℝ Q x)
    (H : 0 < (h (Q x)).det) (S : 0<(actualSpatialJacobian Q x).det) :
    fderiv ℝ Q x (actualOriginalSignedPiolaVector (actualNativeSpatialMetricPull h Q)
       (P ∘ Q) J x)=actualOriginalSignedPiolaVector h P J (Q x) := by
  let R := actualSpatialJacobian Q x
  let M := actualSpatialJacobian P (Q x)
  let V := J (P (Q x))
  let W := actualOriginalSignedPiolaVector (actualNativeSpatialMetricPull h Q) (P ∘ Q) J x
  let W' := actualOriginalSignedPiolaVector h P J (Q x)
  have H0 : 0 < actualHorizontalChartDensity h (Q x) := Real.sqrt_pos.2 H
  have N : IsUnit R.det := isUnit_iff_ne_zero.mpr S.ne'
  have T := actualOriginalProjection_signed_density_to_same_physical_vector M R V
    (actualHorizontalChartDensity h (Q x))
    (actualHorizontalChartDensity (actualNativeSpatialMetricPull h Q) x)
    N H0 (actualOriginalProjection_oriented_metric_source_density h Q x H.le S)
  have B : (fun i=>W i)=R⁻¹.mulVec (fun i=>W' i) := by
    have E := actualOriginalProjection_actual_signed_spatial_transition_jacobian_chain P Q x dP dQ
    have X : (fun i=>W i) =
        (actualHorizontalChartDensity (actualNativeSpatialMetricPull h Q) x)⁻¹ •
          (M*R).adjugate.mulVec V := by
      change ((actualHorizontalChartDensity (actualNativeSpatialMetricPull h Q) x)⁻¹ •
        (actualSpatialJacobian (P ∘ Q) x).adjugate.mulVec V)=_
      rw [E]
    exact X.trans T
  have E := (actual_spatial_transfer_vector (fderiv ℝ Q x) W).symm
  ext i
  change (fderiv ℝ Q x W) i=W' i
  have Z := congrFun E i
  rw [Z]
  change R.mulVec (fun j=>W j) i=W' i
  rw [B,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ N,Matrix.one_mulVec]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_oriented_metric_source_density
#print axioms EMClassification.Tod4.actualOriginalProjection_same_native_signed_scalar_in_oriented_rechart
#print axioms EMClassification.Tod4.actualOriginalProjection_same_native_signed_vector_in_oriented_rechart
