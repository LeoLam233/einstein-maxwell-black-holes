import TOD4_TOD5_S1_ACTUAL_THE_SAME_COMPACT_WEAK_SECTION_HAS_A_TRUE_CLOSED_FLOW_BAND_INSIDE_ITS_ORIGINAL_OPEN_LABEL_BUFFER_R3
import TOD4_TOD5_S1_ACTUAL_THE_SAME_EXACT_ORIGINAL_LABEL_BUFFER_DESCENDS_ITS_WHOLE_TRUE_OPEN_DOC_AND_COMPACT_BAND_LIMITS_R2
namespace EMClassification
open Set Function Filter Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 7600000 in
/-- Use the graph's very own first clock and exact separated DOC
projection to construct a real compact smoothing band on one
chosen compact core. Passing to the ambient physical DOC leaves
both the original band and its visible label unchanged, including
for limits from its open interior. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_a_true_compact_visible_native_core_has_a_real_closed_labelled_band_whose_DOC_limits_all_return_to_it
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let τ := B.catalogue.data.τ
    ∀ (L : Set (Quotient T)) (_LC : IsCompact L) (LW : L⊆G.W),
      (∀ q : (G.W∩closure D : Set (Quotient T)),q.val∈L→(G.Γ q).val∈B.buffer) →
      let K := L∩closure D
      let Γ : K→G.U := fun q=>G.Γ ⟨q.val,⟨LW q.property.1,q.property.2⟩⟩
      ∃ ρ>0,ρ≤G.r∧
        ∃ F : (Icc (-ρ) ρ : Set ℝ)×K→G.U,
          let L' : Set G.Q := (Subtype.val : G.U→G.Q) '' range F
          IsClosedEmbedding F∧IsCompact L'∧L'⊆B.buffer∧
          (∀ z,p (F z)=z.2.val∧τ (F z).val=τ (Γ z.2).val+z.1.val)∧
          (∀ z : G.U,z∈range F↔∃ y : K,p z=y.val∧τ z.val-τ (Γ y).val∈Icc (-ρ) ρ)∧
          ∀ V : Set H.outside,
            (∀ q∈V,∃ l∈L'∩E,P l=q.val)→
            ∀ q∈closure V,∃ l∈L'∩E,P l=q.val := by
  intro G T p P E D τ L LC LW W K Γ
  let j : K→(G.W∩closure D : Set (Quotient T)) := fun q=>⟨q.val,⟨LW q.property.1,q.property.2⟩⟩
  have ΓC : Continuous Γ := G.ΓE.continuous.comp (continuous_subtype_val.subtype_mk _)
  have read (q : K) : p (Γ q)=q.val := G.Γp (j q)
  have buffer (q : K) : (Γ q).val∈B.buffer := W (j q) q.property.1
  obtain ⟨ρ,ρ₀,ρr,F,FE,FC,Fb,_,Fp,exactRead⟩ :=
    actualS1_same_compact_section_flow_band_stays_inside_one_given_true_original_open_label_window
      G.U B.buffer B.catalogue.openSource B.buffer_open G.φ G.r G.T τ B.catalogue.data.τ_read
      K (LC.inter_right isClosed_closure) Γ ΓC read buffer
  let L' : Set G.Q := (Subtype.val : G.U→G.Q) '' range F
  have L'C : IsCompact L' := FC.image continuous_subtype_val
  have L'B : L'⊆B.buffer := by
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact Fb z
  obtain ⟨_,close⟩ := B.actual_the_same_authentic_native_buffer_descends_the_open_DOC_and_keeps_its_own_compact_band_limits
  exact ⟨ρ,ρ₀,ρr,F,FE,L'C,L'B,Fp,exactRead,close L' L'C L'B⟩
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_a_true_compact_visible_native_core_has_a_real_closed_labelled_band_whose_DOC_limits_all_return_to_it
