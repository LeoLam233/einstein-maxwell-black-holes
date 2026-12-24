import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_FORM_R3
import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_SMOOTH_R3

/-! A true widening of the same physical future cones, using the
same positive auxiliary observer form as the compact normalized
null phase. For every positive parameter the original unit cone is
strictly inside. Inclusions become exact at parameter zero. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

def actualS1WidenedObserverConeForm (B : ChartBilinear) (V : SpaceTimeModel) (ε : ℝ) :
    ChartBilinear := B-ε • horizon_auxiliary_observer_form B V

theorem actualS1_widened_observer_quadratic_same_metric
    (B : ChartBilinear) (V u : SpaceTimeModel) (ε : ℝ) :
    actualS1WidenedObserverConeForm B V ε u u=B u u-ε*horizon_auxiliary_observer_form B V u u := by
  rfl

theorem actualS1_widened_observer_preserves_same_future_sign
    (B : ChartBilinear) (S : ∀ u v,B u v=B v u)
    (V u : SpaceTimeModel) (T : B V V<0) (ε : ℝ) (ε0 : 0≤ε) :
    actualS1WidenedObserverConeForm B V ε u V=(1+ε)*B u V ∧
    (actualS1WidenedObserverConeForm B V ε u V<0↔B u V<0) := by
  have A : horizon_auxiliary_observer_form B V u V= -B u V := by
    rw [horizon_auxiliary_observer_form_apply,div_mul_eq_mul_div]
    rw [S V u]
    field_simp [T.ne]
    ring
  have B' : actualS1WidenedObserverConeForm B V ε u V=(1+ε)*B u V := by
    change B u V-ε*horizon_auxiliary_observer_form B V u V=(1+ε)*B u V
    rw [A]
    ring
  refine ⟨B',?_⟩
  rw [B',mul_neg_iff]
  have P : 0<1+ε := by linarith only [ε0]
  constructor
  · rintro (H|H)
    · exact H.2
    · exact (P.not_gt H.1).elim
  · exact fun H=>Or.inl ⟨P,H⟩

theorem actualS1_widened_same_auxiliary_unit_cone_has_strict_margin
    (B : ChartBilinear) (V u : SpaceTimeModel) (ε : ℝ) (ε0 : 0<ε)
    (C : B u u≤0) (U : horizon_auxiliary_observer_form B V u u=1) :
    actualS1WidenedObserverConeForm B V ε u u≤-ε ∧
    actualS1WidenedObserverConeForm B V ε u u<0 := by
  rw [actualS1_widened_observer_quadratic_same_metric,U,mul_one]
  constructor <;> linarith only [C,ε0]

theorem actualS1_widened_cones_nested_on_same_auxiliary_support
    (B : ChartBilinear) (V u : SpaceTimeModel) (a b : ℝ) (A : a≤b)
    (U : 0≤horizon_auxiliary_observer_form B V u u) :
    actualS1WidenedObserverConeForm B V b u u≤actualS1WidenedObserverConeForm B V a u u := by
  rw [actualS1_widened_observer_quadratic_same_metric,actualS1_widened_observer_quadratic_same_metric]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right A U) _

theorem actualS1_widened_written_cone_is_smooth_for_same_observer
    (B : SpaceTimeModel→ChartBilinear) (V : SpaceTimeModel→SpaceTimeModel)
    (a : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (G : ContDiffAt ℝ ∞ B x)
    (W : ContDiffAt ℝ ∞ V x) (A : ContDiffAt ℝ ∞ a x)
        (T : B x (V x) (V x)<0) (u w : SpaceTimeModel) :
    ContDiffAt ℝ ∞ (fun y=>actualS1WidenedObserverConeForm (B y) (V y) (a y) u w) x := by
  let H := fun y=>horizon_auxiliary_observer_form (B y) (V y)
  have HC : ContDiffAt ℝ ∞ H x := horizon_auxiliary_observer_form_smooth_at B V x G W T.ne
  change ContDiffAt ℝ ∞ (fun y=>B y u w-a y*H y u w) x
  exact ((G.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    (A.mul ((HC.clm_apply contDiffAt_const).clm_apply contDiffAt_const))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_widened_observer_quadratic_same_metric
#print axioms EMClassification.Tod4.actualS1_widened_observer_preserves_same_future_sign
#print axioms EMClassification.Tod4.actualS1_widened_same_auxiliary_unit_cone_has_strict_margin
#print axioms EMClassification.Tod4.actualS1_widened_cones_nested_on_same_auxiliary_support
#print axioms EMClassification.Tod4.actualS1_widened_written_cone_is_smooth_for_same_observer