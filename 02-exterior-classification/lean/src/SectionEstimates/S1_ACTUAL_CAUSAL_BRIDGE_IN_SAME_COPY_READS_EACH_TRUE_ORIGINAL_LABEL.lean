import TOD4_TOD5_S1_ACTUAL_THICKENED_LIMIT_IN_SAME_INWARD_COPY_READS_TRUE_LABELLED_PATH_R2
import TOD4_S1_ACTUAL_BOUNDED_WIDER_LIMIT_GIVES_SAME_FINITE_ORIGINAL_CAUSAL_ARC

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- From a true separated-source causal bridge on the same
inward-copy carrier, read the actual original continuous labels.
The equality records the point of that same copy itself, so
endpoint-band membership remains tied to the chosen label. -/
theorem ClassificationInput.actualS1_physical_causal_bridge_in_original_inward_copy_has_own_continuous_native_labels
    (H : ClassificationInput (M:=M) (S:=S)) {X : Type*} [TopologicalSpace X] :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L) (i : K→X),IsClosedEmbedding i→
    ∀ (π : X→M), (∀ x : K,π (i x)=x.val.point) →
    ∀ (b : ℝ→X) (Γ : Set M) (l : ℝ),Continuous b→(∀ t,b t∈range i) →
      ActualS1SameOriginalRoughCausalArc H Γ (π∘b) l →
      ∃ u : ℝ→L,Continuous u ∧
        ActualS1SameOriginalRoughCausalArc H Γ (fun t=>(u t).point) l ∧
        ∀ t,∃ y : K,y.val=u t ∧ i y=b t := by
  classical
  intro L K i IE π read b Γ l B Kb A
  let f : ℝ→K := fun t=>Classical.choose (Kb t)
  have same (t : ℝ) : i (f t)=b t := Classical.choose_spec (Kb t)
  have Fc : Continuous f := IE.isEmbedding.isInducing.continuous_iff.mpr
    (B.congr (fun t=>(same t).symm))
  let u : ℝ→L := Subtype.val ∘ f
  have e : (fun t=>(u t).point)=π∘b := by
    funext t
    exact (read (f t)).symm.trans (congrArg π (same t))
  exact ⟨u,continuous_subtype_val.comp Fc,e.symm ▸ A,fun t=>⟨f t,rfl,same t⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_physical_causal_bridge_in_original_inward_copy_has_own_continuous_native_labels
