import TOD6_OTHER_END_ACTUAL_C30R_TRUE_FINAL_MAXIMAL_SECTION_INWARD_FACE_SAME_CORNER_TANGENTS_AND_MIXED_FLUX_R6
import TOD6_OTHER_END_ACTUAL_C30R_ANY_REGISTERED_REAL_CORNER_OWNS_ITS_ORIGINAL_LIP_KILLING_TANGENCY_AND_FOUR_PHYSICAL_MIXED_FLUX_ROWS_R2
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

namespace ClassificationInput
open Tod4
theorem OriginalOneSideCornerJetBox.the_supplied_registered_double_label_itself_carries_the_true_zero_trace_spacelike_angular_tangent_inward_side_and_four_electromagnetic_Komar_rows_of_its_regular_maximal_section_without_a_global_subset_condition_on_its_germ_representative
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) (D:H.OriginalOneSideCornerJetBox l.point)
    (B:Set M)(reg:l.germ=𝓝[B] l.point)(side:D.actualChosenSideGerm B)
    (time:FutureTimelike H.g H.timeDirection l.point (chartBackward l.point l.point (D.frame (1,0)))):
    D.samePhysicalRegularMaximalSectionMarkedFaceRead B:=by
  classical
  let :T2Space M:=H.hausdorff
  let p:=l.point
  have sh:∀ᶠ x in 𝓝 p,x∈B→x∈H.outside:=by
    obtain ⟨V,⟨a,bank⟩,_,germ⟩:=l.actual
    have inc:V⊆H.outside:=by rcases bank with rfl|rfl;exact a.pos_in;exact a.neg_in
    have eq:𝓝[B] p=𝓝[V] p:=reg.symm.trans germ
    exact (eventuallyEqSet_iff.mp (nhdsWithin_eq_iff_eventuallyEqSet.mp eq)).mono (fun x h hx=>inc (h.mp hx))
  have raw:=OriginalOneSideCornerJetBox.each_registered_true_double_chamber_has_both_native_signed_conormals_annihilating_the_original_Killing_field_on_its_entire_physical_lip_germ_and_all_four_true_mixed_flux_rows_on_both_physical_axes l D B reg side time
  let S₀:=B∩H.outside
  have core:=D.the_fixed_genuine_chamber_transfers_its_original_spacelike_Killing_tangent_and_the_four_physical_mixed_rows_to_every_actual_regular_reflected_maximal_section_in_that_same_register S₀ (fun _ h=>h.2) raw
  unfold OriginalOneSideCornerJetBox.samePhysicalRegularMaximalSectionMarkedFaceRead
  intro e z Y J σ w r χ C bound room axis graph G K sectionRead
  have ty:D.timeActualLip (0:Y)=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
  have j0:J 0=z:=by
    change z+D.frame (D.timeActualLip 0,D.spatialActualLip 0)=z
    rw [ty,D.spatialActualLip_zero,show ((0:ℝ),(0:SpaceModel))=0 from rfl,map_zero,add_zero]
  have x0:χ (0:(ℝ×ℝ)×Y)=p:=by
    apply e.injOn room.self_of_nhds.1 (mem_extChartAt_source p)
    exact axis.self_of_nhds.trans j0
  have tr:Tendsto χ (𝓝 (0:(ℝ×ℝ)×Y)) (𝓝 p):=x0 ▸ room.self_of_nhds.2.1.tendsto
  have near:∀ᶠ a:(ℝ×ℝ)×Y in 𝓝 0,χ a∈e.source ∧ ContinuousAt χ a ∧ (0<a.1.1→0<a.1.2→χ a∈S₀):=by
    filter_upwards [room,tr.eventually sh] with a h real
    refine ⟨h.1,h.2.1,fun lp ln=>?_⟩
    have hb:=h.2.2 lp ln
    exact ⟨hb,real hb⟩
  obtain ⟨trace,enters,derivAndFlux⟩:=core σ w r χ C bound near axis graph
  refine ⟨trace,?_,derivAndFlux⟩
  filter_upwards [enters] with a h
  intro positive
  obtain ⟨up,dn,inside,doc⟩:=h positive
  exact ⟨up,dn,inside.1,doc⟩
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_supplied_registered_double_label_itself_carries_the_true_zero_trace_spacelike_angular_tangent_inward_side_and_four_electromagnetic_Komar_rows_of_its_regular_maximal_section_without_a_global_subset_condition_on_its_germ_representative
