import TOD6_OTHER_END_ACTUAL_THE_TWO_COORDINATE_HEIGHT_PRICES_FOR_ONE_TRUE_SPATIAL_LINEAR_SLOT_GIVE_ONE_OPERATOR_ESTIMATE_FOR_EVERY_TWO_COMPONENT_SCREEN_DIRECTION_R3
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

theorem actual_original_spatial_pullback_gram_quadratic_is_the_true_metric_on_each_entire_two_component_screen_displacement
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q:V→L[ℝ]V→L[ℝ]ℝ) (hSym:∀ x y:V,Q x y=Q y x)
    (J:(ℝ×ℝ)→L[ℝ]V) (u:ℝ×ℝ):
    Q (J u) (J u)=Q (J (1,0)) (J (1,0))*u.1^2+2*Q (J (1,0)) (J (0,1))*u.1*u.2+Q (J (0,1)) (J (0,1))*u.2^2:=by
  let B:=fun x y:ℝ×ℝ => Q (J x) (J y)
  let a:ℝ×ℝ:=(1,0)
  let b:ℝ×ℝ:=(0,1)
  have read(x v:ℝ×ℝ):B x v=v.1*B x a+v.2*B x b:=
    actual_original_linear_screen_scalar_splits_into_its_own_two_genuine_axis_readings ((Q (J x)).comp J) v
  have symm(x y:ℝ×ℝ):B x y=B y x:=hSym (J x) (J y)
  change B u u=B a a*u.1^2+2*B a b*u.1*u.2+B b b*u.2^2
  calc
    B u u=u.1*B u a+u.2*B u b:=read u u
    _=u.1*B a u+u.2*B b u:=by rw [symm u a,symm u b]
    _=u.1*(u.1*B a a+u.2*B a b)+u.2*(u.1*B b a+u.2*B b b):=by rw [read a u,read b u]
    _=_:=by rw [symm b a];ring
end
end EMClassification
#print axioms EMClassification.actual_original_spatial_pullback_gram_quadratic_is_the_true_metric_on_each_entire_two_component_screen_displacement
