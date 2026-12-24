import TOD4_TOD5_S1_ACTUAL_CANONICAL_WEAK_SUPPORT_EXCLUDES_BRIDGES_EVEN_AT_COLLAPSED_BAND_ENDPOINTS_R5
import TOD4_TOD5_S1_ACTUAL_CAUSAL_BRIDGE_IN_SAME_COPY_READS_EACH_TRUE_ORIGINAL_LABEL

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- The genuine limiting bridge in the same inward copy is
ruled out by the original weak support, without inventing a
lift for a general physical arc. Set membership in the two
signed bands is read on the same endpoints of that copy. -/
theorem ClassificationInput.actualS1_true_inward_copy_of_canonical_weak_support_has_no_separated_bridge
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (Aa : a∈H.cutInExterior)
    (S0 : ActualS1RetainedOriginalSides H a)
    {X : Type*} [TopologicalSpace X] (K : Set (ActualS1OriginalLabel H))
    (KG : K⊆actualS1OriginalLabelledWeakSupport H a S0) (i : K→X)
    (IE : IsClosedEmbedding i) (π : X→M) (read : ∀ x : K,π (i x)=x.val.point)
    (A B : Set X)
    (FA : ∀ x : K,i x∈A→x.val∈actualS1OriginalLabelledOldSideBand H a S0.future)
    (PB : ∀ x : K,i x∈B→x.val∈actualS1OriginalLabelledOldSideBand H a S0.past)
    {b : ℝ→X} {l : ℝ} {Γ : Set M} (bc : Continuous b) (BR : ∀ t,b t∈range i)
    (R : ActualS1SameOriginalRoughCausalArc H Γ (π∘b) l)
    (left : b 0∈A) (right : b l∈B) : False := by
  obtain ⟨u,uc,rough,own⟩ :=
    H.actualS1_physical_causal_bridge_in_original_inward_copy_has_own_continuous_native_labels
      K i IE π read b Γ l bc BR R
  have G (t : ℝ) : u t∈actualS1OriginalLabelledWeakSupport H a S0 := by
    obtain ⟨y,Y,_⟩ := own t
    exact Y ▸ KG y.property
  have A' : u 0∈actualS1OriginalLabelledOldSideBand H a S0.future := by
    obtain ⟨y,Y,E⟩ := own 0
    rw [←Y]
    exact FA y (E.symm ▸ left)
  have B' : u l∈actualS1OriginalLabelledOldSideBand H a S0.past := by
    obtain ⟨y,Y,E⟩ := own l
    rw [←Y]
    exact PB y (E.symm ▸ right)
  have Z : ActualS1SameOriginalRoughCausalArc H
      (OriginalExteriorSideGerm.point '' actualS1OriginalLabelledWeakSupport H a S0)
      (fun t=>(u t).point) l := by
    exact ⟨rough.1,rough.2.1,(fun t _=>⟨u t,G t,rfl⟩),rough.2.2.2⟩
  exact H.actualS1_same_canonical_weak_support_excludes_bridge_at_collapsed_tagged_endpoints a Aa S0
    Z u uc (fun _=>rfl) (fun t _=>G t) A' B'

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_inward_copy_of_canonical_weak_support_has_no_separated_bridge
