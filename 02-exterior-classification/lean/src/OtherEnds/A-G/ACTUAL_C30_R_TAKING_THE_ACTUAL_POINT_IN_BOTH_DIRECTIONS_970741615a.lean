import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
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

theorem ClassificationInput.the_real_acausal_DOC_cut_itself_rules_out_either_strict_chronology_between_one_of_its_actual_interior_events_and_an_ambient_limit_point_of_the_very_same_section
    (H:ClassificationInput (M:=M) (S:=S))(C:Set H.outside)
    (ac:∀x y:H.outside,x∈C→y∈C→CausalIn H.g H.timeDirection H.outside x y→x=y)
    (p:H.outside)(inc:p∈C)(q:M)(limit:q∈closure (Subtype.val '' C)):
    ¬Chronological H.g H.timeDirection p.val q ∧ ¬Chronological H.g H.timeDirection q p.val:=by
  have no(x y:H.outside)(xc:x∈C)(yc:y∈C)(reach:Chronological H.g H.timeDirection x.val y.val):False:=by
    have rel:=chronological_to_relative_actual H.g H.timeDirection H.saturatedEnd reach x.property y.property
    have eq:=ac x y xc yc rel
    subst y;exact H.outside_chronological_irrefl x reach
  constructor
  · intro r
    have V:=chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p.val
    obtain ⟨u,up,⟨w,wc,rfl⟩⟩:=mem_closure_iff_nhds.mp limit _ (V.mem_nhds r)
    exact no p w inc wc up
  · intro r
    have V:=chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction p.val
    obtain ⟨u,up,⟨w,wc,rfl⟩⟩:=mem_closure_iff_nhds.mp limit _ (V.mem_nhds r)
    exact no w p wc inc up
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_real_acausal_DOC_cut_itself_rules_out_either_strict_chronology_between_one_of_its_actual_interior_events_and_an_ambient_limit_point_of_the_very_same_section
