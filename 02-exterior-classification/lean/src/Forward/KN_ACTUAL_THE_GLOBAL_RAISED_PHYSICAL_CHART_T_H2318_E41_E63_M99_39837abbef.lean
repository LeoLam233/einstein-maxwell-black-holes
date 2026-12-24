import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_HORIZONTAL_METRIC_ITS_INVERSE_AND_ITS_VOLUME_DENSITY_ALL_HAVE_THE_IDENTITY_CONSTANT_FIRST_JETS_AT_A_TRUE_SPATIAL_NORMAL_POINT_OWNED_BY_THE_ORIGINAL_SECTION_M98
import integration_tod3.PairedFluxActualHorizontalGaussSlot
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford PairedGeometry SwitchedFlux Matrix Set Filter
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def knActualRaisedCurvatureCrossShift (h:SpatialCov2) (X c:SpaceModel→V3) (z:SpaceModel):V3:=
  (h z)⁻¹ *ᵥ ((actualHorizontalChartDensity h z • horizontalCurvatureMatrix (c z)) *ᵥ X z)

theorem kn_actual_native_curvature_matrix_applied_to_shift_is_its_true_oriented_cross_product (v c:V3):
    horizontalCurvatureMatrix c *ᵥ v=cross3 v c:=by
  funext i
  fin_cases i <;> simp [horizontalCurvatureMatrix,Matrix.mulVec,dotProduct,cross3,Fin.sum_univ_succ] <;> ring

theorem kn_actual_the_divergence_of_the_original_physically_raised_curvature_times_shift_is_the_true_divergence_in_the_Gauss_book_because_their_complete_first_jets_agree_at_the_one_normal_point
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sy:∀y∈Ω,∀i j,h y i j=h y j i)
    (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x:SpaceModel) (hx:x∈Ω) (one:h x=1) (flat:∀k i j,normCutSpatialPartial (fun y=>h y i j) x k=0)
    (X c:SpaceModel→V3) (xd:∀i,DifferentiableAt ℝ (fun y=>X y i) x)
    (cd:∀i,DifferentiableAt ℝ (fun y=>c y i) x):
    (∀i,knActualSameSpatialScalarFirstJet (fun y=>knActualRaisedCurvatureCrossShift h X c y i)
      (fun y=>cross3 (X y) (c y) i) x) ∧
    actualHorizontalIntrinsicDivergence h (knActualRaisedCurvatureCrossShift h X c) x=
      actualHorizontalIntrinsicDivergence h (fun y=>cross3 (X y) (c y)) x:=by
  obtain ⟨_,hi,hr⟩:=kn_actual_the_actual_normal_point_of_a_positive_original_spatial_metric_pays_identity_first_jets_for_both_covariant_and_contravariant_metric_and_its_actual_riemannian_volume Ω O h hs sy po x hx one flat
  let Q:=fun z=>actualHorizontalChartDensity h z • horizontalCurvatureMatrix (c z)
  have so(i j:Ix3):DifferentiableAt ℝ (fun z=>horizontalCurvatureMatrix (c z) i j) x:=by
    fin_cases i <;> fin_cases j <;> first | exact differentiableAt_const _ | exact cd _ | exact (cd _).neg
  have o(i j:Ix3):knActualSameSpatialScalarFirstJet (fun z=>Q z i j) (fun z=>horizontalCurvatureMatrix (c z) i j) x:=by
    change knActualSameSpatialScalarFirstJet (fun z=>actualHorizontalChartDensity h z*horizontalCurvatureMatrix (c z) i j) (fun z=>horizontalCurvatureMatrix (c z) i j) x
    simpa only [one_mul] using hr.mul (knActualSameSpatialScalarFirstJet.common (so i j))
  have low(j:Ix3):knActualSameSpatialScalarFirstJet (fun z=>(Q z *ᵥ X z) j) (fun z=>(horizontalCurvatureMatrix (c z) *ᵥ X z) j) x:=
    knActualSameSpatialScalarFirstJet.fin3 (fun k=>(o j k).mul (knActualSameSpatialScalarFirstJet.common (xd k)))
  have J(i:Ix3):knActualSameSpatialScalarFirstJet (fun y=>knActualRaisedCurvatureCrossShift h X c y i) (fun y=>cross3 (X y) (c y) i) x:=by
    have s:=knActualSameSpatialScalarFirstJet.fin3 (fun j=>(hi i j).mul (low j))
    change knActualSameSpatialScalarFirstJet (fun y=>knActualRaisedCurvatureCrossShift h X c y i)
      (fun z=>((1:SpinRealMatrix) *ᵥ (horizontalCurvatureMatrix (c z) *ᵥ X z)) i) x at s
    simpa only [Matrix.one_mulVec,kn_actual_native_curvature_matrix_applied_to_shift_is_its_true_oriented_cross_product] using s
  refine ⟨J,Finset.sum_congr rfl ?_⟩
  intro i _
  have d:=congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (J i).trueDerivative
  change normCutSpatialPartial (fun y=>knActualRaisedCurvatureCrossShift h X c y i) x i=normCutSpatialPartial (fun y=>cross3 (X y) (c y) i) x i at d
  rw [d]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun u:ℝ=>normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis k) i*u) (J k).1

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_divergence_of_the_original_physically_raised_curvature_times_shift_is_the_true_divergence_in_the_Gauss_book_because_their_complete_first_jets_agree_at_the_one_normal_point
