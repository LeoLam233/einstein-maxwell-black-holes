import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_LAMBDA_LABEL_PROJECTS_TO_THE_TRUE_OLD_CUT_CLOSURE_AND_THE_REAL_DOC_FRONTIER_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_SECTION_RELATIVELY_CLOSED
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- A local inverse at a raw Λ label sees the chosen S₀ itself;
both the separated label and the local coordinates may be constrained
to arbitrary prescribed neighborhoods. There is no global lifting
of unrelated causal paths and no compactness premise. -/
theorem ClassificationInput.other_end_actual_original_Lambda_label_in_every_local_inverse_is_approached_by_the_same_labelled_old_component
    (H : ClassificationInput (M:=M) (S:=S)) (x₀:H.cutInExterior)
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hl:l∈closure (H.otherEndActualSeparatedOriginalCut x₀.val))
    {Y:Type*} [TopologicalSpace Y] (e:OpenPartialHomeomorph Y M) (x:Y)
    (hx:x∈e.source) (he:e x=l.point) (V:Set Y) (hV:V∈𝓝 x)
    (U:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))) (hU:U∈𝓝 l) :
    ∃ y∈V∩e.source, ∃ l'∈U∩H.otherEndActualSeparatedOriginalCut x₀.val,
      l'.point=e y ∧ e y∈Subtype.val '' H.actualExteriorSectionComponent x₀ := by
  let π : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)→M := OriginalExteriorSideGerm.point
  have ht := e.map_source hx
  have hInv : ContinuousAt e.symm (e x) := e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds ht)
  have hv : V∈𝓝 (e.symm (e x)) := by rwa [e.left_inv hx]
  let W := e.target∩e.symm ⁻¹' V
  have hW : W∈𝓝 (e x) := inter_mem (e.open_target.mem_nhds ht) (hInv.preimage_mem_nhds hv)
  have hw : W∈𝓝 (π l) := by
    change W∈𝓝 l.point
    rwa [←he]
  have hcπ : Continuous π := OriginalExteriorSideGerm.point_continuous
  obtain ⟨l',hl',hOld⟩ := mem_closure_iff_nhds.mp hl (U∩π ⁻¹' W)
    (inter_mem hU ((hcπ.continuousAt (x:=l)).preimage_mem_nhds hw))
  have ht' : π l'∈e.target := hl'.2.1
  have hv' : e.symm (π l')∈V := hl'.2.2
  obtain ⟨q,hq,hπq⟩ := hOld
  have hSame : H.cutComponent x₀.val=H.actualExteriorSectionComponent x₀ := by
    unfold ClassificationInput.cutComponent ClassificationInput.actualExteriorSectionComponent
    rw [connectedComponentIn_eq_image x₀.property]
  refine ⟨e.symm (π l'),⟨hv',e.map_target ht'⟩,l',⟨hl'.1,⟨q,hq,hπq⟩⟩,(e.right_inv ht').symm,?_⟩
  rw [e.right_inv ht']
  exact ⟨q,hSame ▸ hq,hπq.symm⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_Lambda_label_in_every_local_inverse_is_approached_by_the_same_labelled_old_component
