import TOD6_HORIZON_GENERATOR_ACTUAL_LIFT_WRITTEN_QUADRATIC
import TOD6_HORIZON_GENERATOR_ORIGINAL_INFINITE_LIFT_HEIGHT_FROM_VALUES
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

theorem actual_positive_metric_on_the_reconstructed_graph_direction_and_the_original_canonical_metric_slots_give_one_C30R_lower_height_slope
    (G:Cov2) (x N U B:SpaceTimeModel) (P a κ u speed C:ℝ)
    (hP:0<P) (ha:(1/2:ℝ)≤a) (hC:0≤C)
    (hSym:∀ v w,chartB G x v w=chartB G x w v)
    (hNN:chartB G x N N=0) (hNB:chartB G x N B=0) (hNU:chartB G x N U=a)
    (hw:|chartB G x U U+2*a*κ*(P*u)|≤C*(P*u)^2)
    (hb:|chartB G x U B|≤C*(P*u*u)) (hB:chartB G x B B≤2*u^2)
    (hpos:let v:=(1/P) • U+B+(P*speed+κ*u) • N;0<chartB G x v v):
    -(3*C+2)*u^2≤speed:=by
  let g:=chartB G x
  let ε:=g U U+2*a*κ*(P*u)
  have hr:=horizon_actual_lift_written_quadratic G x N U B (1/P) (P*speed+κ*u) hSym hNN hNB
  have step:0<(-2*a*κ*(P*u)+ε)*(1/P)^2+2*a*(1/P)*(P*speed+κ*u)+2*(1/P)*g U B+g B B:=by
    apply lt_of_lt_of_eq hpos
    rw [hr,hNU]
    dsimp only [g,ε]
    ring
  have H:=horizon_original_infinite_lift_height_from_chart_values P a κ u speed ε (g U B) (g B B) C 2 (1/2)
    hP (by norm_num) ha hC (by norm_num) hw hb hB step
  norm_num at H ⊢
  exact H
end
end EMClassification
#print axioms EMClassification.actual_positive_metric_on_the_reconstructed_graph_direction_and_the_original_canonical_metric_slots_give_one_C30R_lower_height_slope
