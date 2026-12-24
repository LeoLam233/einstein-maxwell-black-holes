import TOD6_HORIZON_GENERATOR_ACTUAL_CUT_CLOSURE_ACHRONAL_R2
import DOC_ACTUAL_CUT_NO_CHRONOLOGY

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A closed original separated label cannot be the projected
endpoint of a strict loop, even if another label projects to
the same spacetime point. A loop would be open in both endpoints
and hence give a strict loop at a genuinely exterior point. -/
theorem ClassificationInput.actualS1_closed_exterior_projection_has_no_strict_chronological_loop
    (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (P : p∈closure H.outside) :
    ¬ Chronological H.g H.timeDirection p p := by
  intro E
  have a := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p
  have b := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction p
  obtain ⟨x,X,Y⟩ := mem_closure_iff_nhds.mp P _ (inter_mem (a.mem_nhds E) (b.mem_nhds E))
  exact H.outside_chronological_irrefl ⟨x,Y⟩ (X.2.trans X.1)

/-- The actual projected closed compact cut is achronal in the
full ambient sense including equal original ambient endpoints,
which may still label distinct separated sides. -/
theorem ClassificationInput.actualS1_original_closed_cut_is_achronal_also_for_equal_ambient_projections
    (H : ClassificationInput (M:=M) (S:=S)) (a b : M)
    (A : a∈closure (range H.cut.inclusion)) (B : b∈closure (range H.cut.inclusion))
    (X : a∈closure H.outside) :
    ¬ Chronological H.g H.timeDirection a b := by
  by_cases E : a=b
  · subst b
    exact H.actualS1_closed_exterior_projection_has_no_strict_chronological_loop a X
  · exact H.actual_original_cut_closure_achronal A B E

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_closed_exterior_projection_has_no_strict_chronological_loop
#print axioms EMClassification.ClassificationInput.actualS1_original_closed_cut_is_achronal_also_for_equal_ambient_projections

