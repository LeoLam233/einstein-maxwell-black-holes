import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_SECOND_JET_OF_A_STATIONARY_RETURN_FIXING_A_REAL_CORNER_SURFACE_GERM_PAYS_THE_COVARIANT_DERIVATIVE_INTERTWINING_OF_ITS_GENUINE_NORMAL_FIELD_R2
import TOD6_OTHER_END_ACTUAL_C30R_A_CONNECTION_PRESERVING_RETURN_FIXING_A_SURFACE_HAS_LOCALLY_CONSTANT_RECIPROCAL_NULL_MULTIPLIERS_WITHOUT_ASSUMING_A_PARALLEL_NORMAL_FRAME_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_actual_original_stationary_return_on_a_fixed_corner_immersion_forces_the_derivative_of_its_true_positive_normal_multiplier_to_vanish_without_any_normal_connection_assumption
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](H:ClassificationInput (M:=M) (S:=S))(P:ℝ)(p:M)
    (j K L:Y→SpaceTimeModel)(a:Y→ℝ)(y:Y)
    (hp:j y∈(extChartAt STModel p).target)
    (hq:H.flow.eval P ((extChartAt STModel p).symm (j y))∈(extChartAt STModel p).source)
    (db:DifferentiableAt ℝ j y)(dk:DifferentiableAt ℝ K y)(da:DifferentiableAt ℝ a y)
    (positive:0<a y)(pair:chartB (coordTensor H.g p) (j y) (L y) (K y)≠0)
    (fix:(H.stationWrite P p p∘j)=ᶠ[𝓝 y]j)
    (top:∀ᶠ z in 𝓝 y,fderiv ℝ (H.stationWrite P p p) (j z) (K z)=a z • K z)
    (bottom:fderiv ℝ (H.stationWrite P p p) (j y) (L y)=(a y)⁻¹ • L y):
    fderiv ℝ a y=0:=by
  let G:=coordTensor H.g p;let F:=H.stationWrite P p p
  let B:=chartB G (j y);let J:=fderiv ℝ F (j y)
  have iso:=H.stationWrite_isometry P p p hp hq
  have native:=H.stationWrite_connection_at P p p hp hq
  have base:F (j y)=j y:=fix.self_of_nhds
  have real(v w:SpaceTimeModel):B (J v) (J w)=B v w:=by
    have x:=iso.pair v w
    change chartB G (F (j y)) (J v) (J w)=B v w at x
    rwa [base] at x
  ext u
  apply a_return_isometry_on_an_actual_fixed_surface_kills_the_normal_multiplier_derivative_by_the_opposite_null_slot_without_requiring_a_parallel_normal G j K a y u B J (L y) dk da positive pair real bottom
  exact the_true_second_jet_of_a_smooth_connection_map_fixing_the_original_surface_germ_intertwines_its_actual_pulled_normal_covariant_derivative G F j K a y u db dk iso.smooth fix native top
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_original_stationary_return_on_a_fixed_corner_immersion_forces_the_derivative_of_its_true_positive_normal_multiplier_to_vanish_without_any_normal_connection_assumption
