import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_INVERSE_NULL_SCREEN_FRAME_READS_THE_RADIAL_COMPONENT_AND_BOTH_TRANSVERSE_COMPONENTS_AS_THE_THREE_ORIGINAL_METRIC_PAIRINGS_R3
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

theorem LightScreen.the_physical_null_tangent_square_is_the_sum_of_its_two_true_screen_rows_squared
    {B:ChartBilinear} {k X Y n:SpaceTimeModel} (h:LightScreen B k X Y)
    (sym:∀ u v,B u v=B v u) (null:B k k=0)
    (kn:B k n=1) (xn:B X n=0) (yn:B Y n=0) (u:SpaceTimeModel) (tangent:B k u=0):
    B u u=(B X u)^2+(B Y u)^2 ∧ ((B X u=0 ∧ B Y u=0) ↔ ∃ a:ℝ,u=a • k):=by
  obtain ⟨J,cols⟩:=h.actual_original_tube_parameter_columns_equiv sym null kn xn yn
  obtain ⟨hr,hb⟩:=h.the_three_inverse_true_null_screen_columns_are_the_original_null_and_spacelike_metric_covectors sym null kn xn yn J cols u
  let a:ℝ:=(J.symm u).1
  have radial:(J.symm u).2.2=0:=hr.trans tangent
  have dec:u=a • k+(B X u) • X+(B Y u) • Y:=by
    calc
      u=J (J.symm u):=(J.apply_symm_apply u).symm
      _=_:=by rw [cols,radial,hb,zero_smul,add_zero]
  constructor
  · calc
      B u u=B (a • k+(B X u) • X+(B Y u) • Y) u:=congrArg (fun w=>B w u) dec
      _=_:=by simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,tangent,mul_zero,zero_add];ring
  · constructor
    · rintro ⟨x,y⟩
      exact ⟨a,by simpa only [x,y,zero_smul,add_zero] using dec⟩
    · rintro ⟨c,rfl⟩
      simp only [map_smul,smul_eq_mul,sym X k,sym Y k,h.kX,h.kY,mul_zero,and_self]
end
end EMClassification
#print axioms EMClassification.LightScreen.the_physical_null_tangent_square_is_the_sum_of_its_two_true_screen_rows_squared
