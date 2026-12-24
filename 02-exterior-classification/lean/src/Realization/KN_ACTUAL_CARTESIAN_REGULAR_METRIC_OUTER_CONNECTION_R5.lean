
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_INVERSE_ADM_FAR_ROOM_R3
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_SPATIAL_JETS_RESTRICT_AFFINE_R3
import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_COMPACT_METRIC_ALL_AXES_R6
import TOD2_REALIZATION_ACTUAL_COMPACT_DERIVATIVE_PROFILE_SMOOTH_R6
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2

/-! Genuine regular written metric and its exact metric-connection
jet on every far point of the same shifted Cartesian chart. -/
namespace EMClassification.KNConverse
open Set Filter Function Matrix ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2080000
local notation "E" => SpaceTimeModel

def knActualOuterCartesianMetricRoom (P:Parameters) : Set E :=
  {z|spatialOf z≠0}∩(fun z=>originalActualRadiusDirection (spatialOf z))⁻¹'(knActualCompactADMRoom P)

theorem kn_actual_compact_shifted_cartesian_written_metric_is_symmetric
    (P:Parameters) (z:E) (i j:Ix4) :
    knActualCompactWrittenMetric P z i j=knActualCompactWrittenMetric P z j i := by
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · rfl
  · rfl
  · rfl
  · unfold knActualCompactWrittenMetric knActualCompactMetricSlots
    change (if a=b then (1:ℝ) else 0)+_ = (if b=a then (1:ℝ) else 0)+_
    by_cases hh:a=b
    · subst b
      rfl
    · unfold knActualShiftedCompactSpatialLinear
      simp only [ite_eq_right hh,ite_eq_right (Ne.symm hh)]
      ring

theorem kn_actual_same_shifted_cartesian_outer_room_regular
    (P:Parameters) :
    let W:=knActualOuterCartesianMetricRoom P
    let G:=knActualCompactWrittenMetric P
    IsOpen W ∧ (∀i j,ContDiffOn ℝ ∞ (fun z:E=>G z i j) W)∧
    ∀z∈W,MetricConnectionAt G z ∧ MetricJetAt G z ∧ (G z).det≠0 := by
  intro W G
  let L:=knActualCartesianSpatialCL
  let U:Set E:=L ⁻¹' ({0}ᶜ:Set SpaceModel)
  let H:E→ℝ×SpaceModel:=fun z=>originalActualRadiusDirection (L z)
  have Uo:IsOpen U:=isClosed_singleton.isOpen_compl.preimage L.continuous
  have R (z:E) : spatialOf z=L z:=(kn_actual_shifted_Cartesian_spatial_projection_is_published z).symm
  have A:W=U∩H ⁻¹'(knActualCompactADMRoom P):=by
    ext z
    change (spatialOf z≠0∧originalActualRadiusDirection (spatialOf z)∈knActualCompactADMRoom P) ↔ _
    rw [R]
    rfl
  have B : ContDiffOn ℝ ∞ H U:=by
    have Q := (original_actual_reciprocal_radius_smooth_away_from_zero.comp L.contDiff.contDiffOn
      (show MapsTo L U ({0}ᶜ:Set SpaceModel) from fun _ U=>U))
    have N := (actual_euclidean_unit_direction_smooth_on_punctured_space.comp L.contDiff.contDiffOn
      (show MapsTo L U ({0}ᶜ:Set SpaceModel) from fun _ U=>U))
    exact Q.prodMk N
  have W₀:IsOpen W:=by
    rw [A]
    exact B.continuousOn.isOpen_inter_preimage Uo (kn_actual_same_compact_ADM_room_inverse_functions P).2.1
  have hs:ContDiffOn ℝ ∞ H W:=B.mono (A.symm ▸ inter_subset_left)
  have Gs (i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) W:=by
    have D : (fun z=>G z i j)=(fun z=>knActualCompactPhysicalMatrix P z i j)∘H:=by
      funext z
      change knActualCompactMetricSlots P (‖spatialOf z‖⁻¹) (WithLp.ofLp (originalActualEuclideanDirection (spatialOf z))) i j=_
      rw [R]
      rfl
    rw [D]
    apply (kn_actual_compact_matrix_all_coefficients_smooth P i j).comp hs
    intro z Z
    have T:originalActualRadiusDirection (spatialOf z)∈knActualCompactADMRoom P:=Z.2
    rw [R] at T
    exact T.1.1
  have Det (z:E) (Z:z∈W):(G z).det≠0:=by
    have Q:originalActualRadiusDirection (spatialOf z)∈knActualCompactADMRoom P:=Z.2
    exact Q.1.2.1
  refine ⟨W₀,Gs,fun z Z=>?_⟩
  obtain ⟨C,J⟩:=horizon_written_metricConnectionAt_of_smooth_coefficients G W₀ Gs Det
    (kn_actual_compact_shifted_cartesian_written_metric_is_symmetric P) Z
  exact ⟨C,J,Det z Z⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_compact_shifted_cartesian_written_metric_is_symmetric
#print axioms EMClassification.KNConverse.kn_actual_same_shifted_cartesian_outer_room_regular
