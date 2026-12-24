import TOD2_REALIZATION_KN_S0_TRUE_ORIGINAL_PRIMITIVE_R9
import TOD2_REALIZATION_KN_S0_TRUE_COROTATING_CHART_R4
import TOD2_REALIZATION_KN_S0_PRODUCT_EXACT_ELECTROVAC_R8
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_REGULAR_R10

/-! Register the actual prescribed primitive and read the actual
s=0 metric as the corotating pull of the physical product. Equality
holds on the full original open box, and hence is Ricci-germ data. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_sZero_same_actual_sigma_is_density
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    let σ := sigma P (axisRead 1 y) (actualKNWrittenS y)
    Complex.normSq (knWrittenComplexU P.spin y)=σ⁻¹ ∧
      knWrittenComplexDensity P.spin y=(σ⁻¹:ℝ) := by
  obtain ⟨r0,_,_,_,_⟩ := kn_offshell_actual_written_exterior_positivity P y hy
  have H : knNormalizedDensity (axisRead 1 y) P.spin (-axisRead 2 y)=
      (sigma P (axisRead 1 y) (actualKNWrittenS y))⁻¹ := by
    unfold knNormalizedDensity sigma radialA actualKNWrittenS
    congr 1
    ring
  constructor
  · rw [kn_actual_written_positive_oriented_U_read,
      (kn_offshell_original_inverse_and_density _ _ _ r0).2.2.1,H]
  · rw [kn_actual_written_density_value _ _ r0,H]

theorem kn_sZero_own_primitive_matches_rank_canonical_slots
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    let s := actualKNWrittenS y
    let σ := sigma P (axisRead 1 y) s
    knSeedOriginalPrimitive P.spin y=knSeedRankOnePrimitive P.spin s σ := by
  let s := actualKNWrittenS y
  let σ := sigma P (axisRead 1 y) s
  have d : knWrittenComplexDensity P.spin y=((σ⁻¹:ℝ):ℂ) :=
    (kn_sZero_same_actual_sigma_is_density P y hy).2
  funext i
  unfold knSeedOriginalPrimitive knSeedRankOnePrimitive knWrittenDensityEta
  rw [d,kn_actual_written_eta_read_positive_angle P.spin y i]
  change (knCot 0 i-(σ⁻¹:ℝ)*knEta P.spin (-axisRead 2 y) i).re=
    stationTime i-σ⁻¹*knOrientedPhaseCoframe 0 P.spin s 0 i
  fin_cases i <;>
    simp [knEta,knCot,stationTime,knOrientedPhaseCoframe,Complex.sub_re,
      Complex.mul_re,Complex.mul_im,-Complex.ofReal_pow,s,actualKNWrittenS]

theorem kn_sZero_true_registered_metric_is_physical_corotating_pull
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    let t := Real.pi/2
    let U := originalU (actualKNWrittenErnst P)
    let w := fun _ : ℝ=>knSeedOriginalPrimitive P.spin
    let g := seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
    registeredAngleMetric (actualKNWrittenMetric P) U w t y=
      actualCoordinatePull (knSeedActualCorotatingChart P.spin) g y := by
  let r := axisRead 1 y
  let s := actualKNWrittenS y
  let σ := sigma P r s
  have D : σ≠0 := (kn_offshell_actual_written_exterior_positivity P y hy).2.2.2.2.ne'
  have hD : registeredAngleD (originalU (actualKNWrittenErnst P)) (Real.pi/2) y=σ⁻¹ := by
    unfold registeredAngleD
    rw [kn_sZero_actual_angle_uses_U,kn_actual_written_Ernst_originalU]
    exact (kn_sZero_same_actual_sigma_is_density P y hy).1
  have w : knSeedOriginalPrimitive P.spin y=knSeedRankOnePrimitive P.spin s σ :=
    kn_sZero_own_primitive_matches_rank_canonical_slots P y hy
  dsimp only
  unfold registeredAngleMetric transformedPhysicalMetric actualCoordinatePull
  dsimp only
  rw [hD,w,kn_sZero_actual_corotating_jacobian]
  change actualRankMetric (knSamePhysicalMetric (radialA P r) P.spin s (radialDelta P r) σ)
      stationTime (knSeedRankOnePrimitive P.spin s σ) σ⁻¹=
    (knSeedCorotatingJacobian P.spin).transpose*
      seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
        (knSeedActualCorotatingChart P.spin y)*knSeedCorotatingJacobian P.spin
  have K := kn_sZero_actual_rank_metric_is_true_product_pull (radialA P r) P.spin s (radialDelta P r) σ rfl D
  calc
    _=(knSeedCorotatingJacobian P.spin).transpose*actualKNSeedProductMetric (radialDelta P r) s*
      knSeedCorotatingJacobian P.spin := K
    _=_ := by
      unfold seedPhysicalProductField
      rw [kn_sZero_corotating_axis_rq P.spin y 1 (by decide),
        kn_sZero_corotating_axis_rq P.spin y 2 (by decide)]
      rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_same_actual_sigma_is_density
#print axioms EMClassification.KNConverse.kn_sZero_own_primitive_matches_rank_canonical_slots
#print axioms EMClassification.KNConverse.kn_sZero_true_registered_metric_is_physical_corotating_pull
