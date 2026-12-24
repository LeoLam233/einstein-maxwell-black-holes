import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_HORIZONTAL_METRIC_ITS_INVERSE_AND_ITS_VOLUME_DENSITY_ALL_HAVE_THE_IDENTITY_CONSTANT_FIRST_JETS_AT_A_TRUE_SPATIAL_NORMAL_POINT_OWNED_BY_THE_ORIGINAL_SECTION_M98
import integration_tod3.PairedFluxActualHorizontalGaussSlot
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford PairedGeometry SwitchedFlux Set Filter
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

def knActualNativeLowerContorsionSlots (Ω:SpinRealMatrix) (v:V3) (i j l:Ix3):ℝ:=
  (Ω i j*v l-Ω j l*v i+Ω l i*v j)/2

def knActualNativeRaisedPhysicalContorsion (h:SpatialCov2) (ρ:SpaceModel→ℝ) (X c:SpaceModel→V3) (i j k:Ix3) (z:SpaceModel):ℝ:=
  ∑l:Ix3,(h z)⁻¹ k l*knActualNativeLowerContorsionSlots ((ρ z) • horizontalCurvatureMatrix (c z)) (h z *ᵥ X z) i j l

theorem kn_actual_the_physically_raised_horizontal_contorsion_with_variable_metric_and_density_has_its_true_center_value_and_entire_first_differential_equal_to_the_normal_euclidean_expression_without_equality_in_a_neighborhood
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2)
    (hs:∀i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sy:∀y∈Ω,∀i j,h y i j=h y j i)
    (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x:SpaceModel) (hx:x∈Ω) (one:h x=1) (flat:∀k i j,normCutSpatialPartial (fun y=>h y i j) x k=0)
    (X c:SpaceModel→V3) (xd:∀i,DifferentiableAt ℝ (fun y=>X y i) x)
    (cd:∀i,DifferentiableAt ℝ (fun y=>c y i) x) (i j k:Ix3):
    let C:=knActualNativeRaisedPhysicalContorsion h (actualHorizontalChartDensity h) X c i j k
    knActualSameSpatialScalarFirstJet C (fun z=>horizontalContorsionSlot (X z) (c z) i j k) x:=by
  intro C
  obtain ⟨hg,hi,hr⟩:=kn_actual_the_actual_normal_point_of_a_positive_original_spatial_metric_pays_identity_first_jets_for_both_covariant_and_contravariant_metric_and_its_actual_riemannian_volume Ω O h hs sy po x hx one flat
  let ρ:=actualHorizontalChartDensity h
  let Q:=fun z=>ρ z • horizontalCurvatureMatrix (c z)
  let L:=fun z=>h z *ᵥ X z
  have low(a:Ix3):knActualSameSpatialScalarFirstJet (fun z=>L z a) (fun z=>X z a) x:=by
    have T:=knActualSameSpatialScalarFirstJet.fin3 (fun b=>(hg a b).mul (knActualSameSpatialScalarFirstJet.common (xd b)))
    change knActualSameSpatialScalarFirstJet (fun z=>(h z *ᵥ X z) a) (fun z=>((1:SpinRealMatrix) *ᵥ X z) a) x at T
    simpa only [Matrix.one_mulVec] using T
  have smoothQ(a b:Ix3):DifferentiableAt ℝ (fun z=>horizontalCurvatureMatrix (c z) a b) x:=by
    fin_cases a <;> fin_cases b <;> first | exact differentiableAt_const _ | exact cd _ | exact (cd _).neg
  have omega(a b:Ix3):knActualSameSpatialScalarFirstJet (fun z=>Q z a b) (fun z=>horizontalCurvatureMatrix (c z) a b) x:=by
    have T:=hr.mul (knActualSameSpatialScalarFirstJet.common (smoothQ a b))
    change knActualSameSpatialScalarFirstJet (fun z=>actualHorizontalChartDensity h z*horizontalCurvatureMatrix (c z) a b) (fun z=>horizontalCurvatureMatrix (c z) a b) x
    simpa only [one_mul] using T
  have cols(l:Ix3):knActualSameSpatialScalarFirstJet (fun z=>knActualNativeLowerContorsionSlots (Q z) (L z) i j l)
      (fun z=>horizontalContorsionSlot (X z) (c z) i j l) x:=
    ((((omega i j).mul (low l)).sub ((omega j l).mul (low i))).add ((omega l i).mul (low j))).div_const 2
  have tot:=knActualSameSpatialScalarFirstJet.fin3 (fun l=>(hi k l).mul (cols l))
  change knActualSameSpatialScalarFirstJet C (fun z=>((1:SpinRealMatrix) *ᵥ (fun l=>horizontalContorsionSlot (X z) (c z) i j l)) k) x at tot
  simp only [Matrix.one_mulVec] at tot
  exact tot

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_physically_raised_horizontal_contorsion_with_variable_metric_and_density_has_its_true_center_value_and_entire_first_differential_equal_to_the_normal_euclidean_expression_without_equality_in_a_neighborhood
