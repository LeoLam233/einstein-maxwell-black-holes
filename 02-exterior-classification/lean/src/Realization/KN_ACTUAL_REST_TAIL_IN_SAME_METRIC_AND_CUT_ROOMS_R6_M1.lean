
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_REGULAR_METRIC_OUTER_CONNECTION_R5
import TOD2_REALIZATION_KN_ACTUAL_SAME_FAR_WRITTEN_CUT_H_K_AFFALLOFF_R8_M1
import TOD2_REALIZATION_KN_ACTUAL_SAME_MARKED_CUT_CARTESIAN_AND_COFINAL_TUBE_R2

/-! A single cofinal radius is enough for the actual KN cut,
its AFFalloff estimates and all far physical metric and clock data. -/
namespace EMClassification.KNConverse
open Set Function Metric Filter Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel

theorem kn_actual_one_cofinal_rest_tail_stays_in_entire_native_regular_room
    (P:Parameters) (ρ τ R₀:ℝ) (hρ:0≤ρ) :
    let G:=knActualCompactWrittenMetric P
    let b:=originalActualAffineCartesianTimeSlice τ
    ∃ R≥max 1 (max R₀ (outer P+2*ρ-P.M)),
      AFFalloff R 1 (fun x i j=>inducedCoord G b x i j)
        (fun x i j=>secondCoord G b (fun _=>originalActualInverseClockNormal (G (b x))) x i j) ∧
      (∀z∈restTail R,z∈knActualShiftedFourCartesianOpen P∧
        z∈knActualOuterCartesianMetricRoom P∧knActualShiftedCompactDelta P (‖spatialOf z‖⁻¹)≠0∧
        G z 0 0<0∧((G z)⁻¹) 0 0<0) := by
  intro G b
  obtain ⟨R,R₁,Q,F⟩:=kn_actual_same_written_affine_cut_has_true_h_K_AF P τ (max R₀ (outer P+2*ρ-P.M))
  refine ⟨R,R₁,F,?_⟩
  intro z Z
  have T:1<‖spatialOf z‖:=((le_max_left _ _).trans R₁).trans_lt Z
  have N:spatialOf z≠0:=norm_pos_iff.mp (zero_lt_one.trans T)
  have H:originalActualRadiusDirection (spatialOf z)∈knActualCompactADMRoom P:=Q _ Z
  have Delta:knActualShiftedCompactDelta P (‖spatialOf z‖⁻¹)≠0:=H.1.1.2
  have x₀:outer P-P.M<‖spatialOf z‖:=by
    have bound:outer P+2*ρ-P.M≤R:=((le_max_right _ _).trans (le_max_right _ _)).trans R₁
    change R<‖spatialOf z‖ at Z
    linarith only [bound,Z,hρ]
  have Qx:z∈knActualShiftedFourCartesianOpen P:=by
    change outer P-P.M<‖knActualCartesianSpatialCL z‖
    rw [kn_actual_shifted_Cartesian_spatial_projection_is_published]
    exact x₀
  exact ⟨Qx,⟨N,H⟩,Delta,H.2.1,H.2.2⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_one_cofinal_rest_tail_stays_in_entire_native_regular_room
