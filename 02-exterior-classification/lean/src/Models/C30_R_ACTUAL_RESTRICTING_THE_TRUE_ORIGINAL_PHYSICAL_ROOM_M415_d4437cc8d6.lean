import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin

/-! The relative mesh changes only chart domains, not the maps, metric,
or physical phase of the original section. An improved spinor on the
restricted atlas is therefore exactly the same germ on that original
native chart. Its index, open set and value at the marked point are not
reselected. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_a_true_improved_spin_germ_on_the_restricted_native_atlas_is_the_same_improved_germ_on_its_original_physical_chart_without_a_new_spinor
    {Q:Type*} [TopologicalSpace Q] (A B:ActualSpatialMetricAtlas Q)
    (same:∀ p,B.metric p=A.metric p ∧ (B.chart p:Q→SpaceModel)=A.chart p ∧
      ((B.chart p).symm:SpaceModel→Q)=(A.chart p).symm)
    (inside:∀p,(B.chart p).source⊆(A.chart p).source ∧ (B.chart p).target⊆(A.chart p).target)
    (u:Q→ℝ) (x:Q) (L:ActualLocalImprovedLimitAtPoint B u x) :
    ∃L₀:ActualLocalImprovedLimitAtPoint A u x,
      L₀.index=L.index ∧ L₀.domain=L.domain ∧ L₀.spin=L.spin := by
  have point:A.chart L.index x=B.chart L.index x := (congrFun (same L.index).2.1 x).symm
  let L₀:ActualLocalImprovedLimitAtPoint A u x := {
    index := L.index
    contains := (inside L.index).1 L.contains
    domain := L.domain
    open_domain := L.open_domain
    in_target := L.in_target.trans (inside L.index).2
    center := point.symm ▸ L.center
    spin := L.spin
    smooth := L.smooth
    center_positive := point.symm ▸ L.center_positive
    improved := by
      intro y hy i
      rw [←(same L.index).1,←(same L.index).2.2]
      exact L.improved y hy i }
  exact ⟨L₀,rfl,rfl,rfl⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_improved_spin_germ_on_the_restricted_native_atlas_is_the_same_improved_germ_on_its_original_physical_chart_without_a_new_spinor
