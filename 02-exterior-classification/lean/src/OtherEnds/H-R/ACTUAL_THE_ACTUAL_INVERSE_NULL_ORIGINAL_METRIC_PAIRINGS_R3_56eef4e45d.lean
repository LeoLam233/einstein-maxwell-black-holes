import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_CENTRAL_JET_INVERSE_R2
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

theorem LightScreen.the_three_inverse_true_null_screen_columns_are_the_original_null_and_spacelike_metric_covectors
    {B:ChartBilinear} {k X Y n:SpaceTimeModel} (h:LightScreen B k X Y)
    (sym:∀ u v,B u v=B v u) (null:B k k=0)
    (kn:B k n=1) (xn:B X n=0) (yn:B Y n=0)
    (J:OriginalGeneratorTubeParameters≃L[ℝ]SpaceTimeModel)
    (columns:∀ q:OriginalGeneratorTubeParameters,J q=q.1 • k+q.2.1.1 • X+q.2.1.2 • Y+q.2.2 • n):
    ∀ u:SpaceTimeModel,(J.symm u).2.2=B k u ∧ (J.symm u).2.1=(B X u,B Y u):=by
  intro u
  obtain ⟨q,rfl⟩:=J.surjective u
  rw [J.symm_apply_apply,columns]
  have xk: B X k=0:=(sym X k).trans h.kX
  have yk: B Y k=0:=(sym Y k).trans h.kY
  have yx: B Y X=0:=(sym Y X).trans h.XY
  constructor <;> simp only [map_add,map_smul,smul_eq_mul,null,kn,xn,yn,h.kX,h.kY,h.XX,h.YY,h.XY,xk,yk,yx,mul_zero,mul_one,add_zero,zero_add]
end
end EMClassification
#print axioms EMClassification.LightScreen.the_three_inverse_true_null_screen_columns_are_the_original_null_and_spacelike_metric_covectors
