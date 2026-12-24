import TOD4_TOD5_S1_ACTUAL_INWARD_FLOW_ORIGINAL_LABEL_ENDPOINT_UNIQUENESS_AND_EMBEDDING_R4
import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATIONS_RESTORE_ACTUAL_HALF_LINE_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Once a true thickened path limit is contained in the copied
separated compact carrier, the inverse of that same compact
embedding reads a genuine continuous original label. The
thickened projection on that carrier reads the original physical
point. No selection of ambient labels is made at any event. -/
theorem ClassificationInput.actualS1_thickened_path_limit_in_true_inward_copy_has_same_original_label_lift
    (H : ClassificationInput (M:=M) (S:=S)) {X J : Type*} [TopologicalSpace X] [TopologicalSpace J] :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (i : K→X),Topology.IsClosedEmbedding i→
    ∀ (π : X→M), (∀ x : K,π (i x)=x.val.point) →
    ∀ b : J→X,Continuous b→(∀ t,b t∈range i) →
    ∃ a : J→L,Continuous a ∧ ∀ t,a t∈K ∧ (a t).point=π (b t) := by
  classical
  intro L K i IE π read b B mem
  let u : J→K := fun t=>Classical.choose (mem t)
  have E (t : J) : i (u t)=b t := Classical.choose_spec (mem t)
  have U : Continuous u := IE.isEmbedding.isInducing.continuous_iff.mpr
    (B.congr (fun t=>(E t).symm))
  refine ⟨Subtype.val∘u,continuous_subtype_val.comp U,fun t=>⟨(u t).property,?_⟩⟩
  exact (read (u t)).symm.trans (congrArg π (E t))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_thickened_path_limit_in_true_inward_copy_has_same_original_label_lift