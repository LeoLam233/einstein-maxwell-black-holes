import TOD6_OTHER_END_ACTUAL_SIDE_GERM_TRANSFERS_NEARBY_CLOSURE
import TOD6_OTHER_END_ACTUAL_ON_EACH_ACTUAL_SELECTED_DOUBLE_HORIZON_SHEET_THE_ORIGINAL_ANGULAR_FOOT_AND_THE_NEGATIVE_RETURN_CLOCK_FORM_GENUINE_RECIPROCAL_SMOOTH_COORDINATES_FOR_THE_FLOW_OUT_OF_THE_REAL_COMMON_CORNER_R2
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

theorem two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point
    {X:Type*} [TopologicalSpace X] {sheets:X→Set (Set X)} (l:OriginalExteriorSideGerm sheets) (U V:Set X)
    (u:l.germ=𝓝[U] l.point) (v:l.germ=𝓝[V] l.point):
    (∀ᶠ x in 𝓝 l.point,x∈U ↔ x∈V) ∧ ∀ᶠ x in 𝓝 l.point,x∈closure U ↔ x∈closure V:=by
  have eq:𝓝[U] l.point=𝓝[V] l.point:=u.symm.trans v
  have same:∀ᶠ x in 𝓝 l.point,x∈U ↔ x∈V:=eventuallyEqSet_iff.mp (nhdsWithin_eq_iff_eventuallyEqSet.mp eq)
  obtain ⟨W,op,at0,close⟩:=other_end_actual_locally_same_side_has_locally_same_closure U V same
  have stay:∀ᶠ y in 𝓝 l.point,y∈W:=op.mem_nhds at0
  exact ⟨same,stay.mono (fun _ h=>close _ h)⟩
end
end EMClassification
#print axioms EMClassification.two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point
