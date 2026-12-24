import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED
import TOD4_TOD5_S1_ACTUAL_EVERY_SUFFICIENTLY_LARGE_ORIGINAL_TRUNCATION_RETAINS_ITS_ACTUAL_SELECTED_OLD_ANCHOR_LABEL_R3
namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 9700000 in
/-- One actual chosen point of the selected asymptotically
flat tail fixes the original cut component. Every canonical
label of that actual tail with radius at most R remains in
the very same R-truncated original weak cut. This gives the
closed annuli used to make the unaltered strictly spacelike
attachment, rather than postulating an annulus of another
old component. -/
theorem ClassificationInput.actualS1_the_exact_selected_far_old_component_and_native_truncation_keep_all_its_own_radial_annuli
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.FarLabel) :
    ∃ l : H.FarLabel→ActualS1OriginalLabel H,Continuous l ∧
      (∀ z,(l z).point=H.selectedEnd.ι z.val)∧
      (∀ z,l z∈H.otherEndActualSeparatedOriginalCut (H.actualTailCut x₀).val)∧
      ∀ R≥H.R,∀ z : H.FarLabel,‖z.val‖≤R→
        l z∈H.actualS1SelectedTruncatedOldClosure (H.actualTailCut x₀) R := by
  classical
  let s (z : H.FarLabel) : H.outside := (H.actualTailCut z).val
  have e (z : H.FarLabel) : (s z).val=H.selectedEnd.ι z.val := H.actualTailCut_val z
  have sC : Continuous s := by
    apply continuous_induced_rng.mpr
    have E : (Subtype.val : H.outside→M)∘s=fun z : H.FarLabel=>H.selectedEnd.ι z.val := funext e
    rw [E]
    exact H.selectedEnd.smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun z=>H.beyond_original_radius.trans z.property)
  have pos : 0≤H.R := (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le
  let _ : PreconnectedSpace H.FarLabel :=
    isPreconnected_iff_preconnectedSpace.mp (actualFarSpatialTail_pathConnected H.R pos).isConnected.isPreconnected
  have sP : range s⊆H.cutInExterior := by
    rintro _ ⟨z,rfl⟩
    exact (H.actualTailCut z).property
  have full : range s⊆H.cutComponent (s x₀) :=
    (isPreconnected_range sC).subset_connectedComponentIn (mem_range_self x₀) sP
  let Y (z : M) (Z : z∈H.outside) : OriginalLocalExteriorBranchPair H.outside z :=
    Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure Z))
  let l := originalActualExteriorCanonicalInterior H.outside Y∘s
  have lc : Continuous l := (original_actual_canonical_interior_continuous H.outside Y).comp sC
  have read (z : H.FarLabel) : (l z).point=H.selectedEnd.ι z.val := e z
  have label (z : H.FarLabel) : l z∈H.otherEndActualSeparatedOriginalCut (H.actualTailCut x₀).val :=
    ⟨s z,full (mem_range_self z),rfl⟩
  refine ⟨l,lc,read,label,?_⟩
  intro R HR z Z
  apply subset_closure
  refine ⟨label z,?_⟩
  rintro ⟨q,Q,eq⟩
  have q₀ : H.selectedEnd.R₀<‖q‖ := (H.beyond_original_radius.trans_le HR).trans Q
  have z₀ : H.selectedEnd.R₀<‖z.val‖ := H.beyond_original_radius.trans z.property
  have A : H.selectedEnd.ι q=H.selectedEnd.ι z.val := eq.trans (read z)
  have tz : q=z.val := congrArg Subtype.val
    (H.selectedEnd.embedded.injective A :
      (⟨q,q₀⟩ : {v : SpaceModel // H.selectedEnd.R₀<‖v‖})=⟨z.val,z₀⟩)
  exact (not_lt_of_ge Z) (tz ▸ Q)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_exact_selected_far_old_component_and_native_truncation_keep_all_its_own_radial_annuli
