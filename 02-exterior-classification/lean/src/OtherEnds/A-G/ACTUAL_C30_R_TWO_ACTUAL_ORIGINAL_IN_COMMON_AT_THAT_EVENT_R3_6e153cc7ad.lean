import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_COMPLETION_HAUSDORFF_R9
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

theorem ClassificationInput.two_actual_exterior_side_germs_at_one_physical_event_agree_when_the_common_original_interior_of_their_own_two_representatives_accumulates_at_that_event
    [MeasurableSpace M][BorelSpace M][T2Space M](H:ClassificationInput (M:=M) (S:=S))
    (x y:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(base:x.point=y.point)(U V:Set M)
    (ux:x.germ=𝓝[U] x.point)(vy:y.germ=𝓝[V] y.point)(common:x.point∈closure (U∩V))(ue:U⊆H.outside):x=y:=by
  let h:Filter M:=𝓝[U∩V] x.point
  have hne:NeBot h:=mem_closure_iff_nhdsWithin_neBot.mp common
  have hx:h≤x.germ:=by rw [ux];exact nhdsWithin_mono _ inter_subset_left
  have hy:h≤y.germ:=by rw [vy,←base];exact nhdsWithin_mono _ inter_subset_right
  have e:x.point∈closure H.outside:=closure_mono (inter_subset_left.trans ue) common
  let A:=Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure e)
  have no(Pos Neg:Set M)(hp:x.germ=𝓝[Pos] x.point)(hn:y.germ=𝓝[Neg] x.point)(dis:Disjoint Pos Neg):False:=by
    have a:Pos∈x.germ:=by rw [hp];exact self_mem_nhdsWithin
    have b:Neg∈y.germ:=by rw [hn];exact self_mem_nhdsWithin
    have k:Pos∩Neg∈h:=inter_mem (hx a) (hy b)
    rw [disjoint_iff_inter_eq_empty.mp dis] at k
    exact Filter.empty_notMem h k
  rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside x.point A x rfl with a|a <;>
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside x.point A y base.symm with b|b
  · exact original_exterior_side_germs_eq_on_point_and_filter x y base (a.2.trans b.2.symm)
  · exact (no _ _ a.2 b.2 A.disjoint_sides).elim
  · exact (no _ _ a.2 b.2 A.disjoint_sides.symm).elim
  · exact original_exterior_side_germs_eq_on_point_and_filter x y base (a.2.trans b.2.symm)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.two_actual_exterior_side_germs_at_one_physical_event_agree_when_the_common_original_interior_of_their_own_two_representatives_accumulates_at_that_event
