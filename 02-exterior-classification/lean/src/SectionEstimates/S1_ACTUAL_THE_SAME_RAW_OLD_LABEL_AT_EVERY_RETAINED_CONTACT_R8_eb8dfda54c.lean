import TOD4_TOD5_S1_ACTUAL_THE_RAW_GAMMA_WITH_ITS_TRUE_INVERSE_CATALOGUE_ALSO_OWNS_THE_EXACT_OPEN_OLD_LABEL_BUFFER_R2
import TOD4_TOD5_S1_ACTUAL_ONE_GENUINE_WRITTEN_WEAK_ROOM_PAYS_ITS_CLOSED_LIPSCHITZ_HEIGHT_AND_ALMOST_EVERYWHERE_OWN_PHYSICAL_CONORMAL_R11

namespace EMClassification
open Set Filter Function Topology Metric MeasureTheory Tod4
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 6200000 in
/-- The exact native weak price is on the actual smooth
catalogue and the actual original short quotient, without an
independent endpoint-jet assumption. Every originally
retained label lies in the same selected physical buffer. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_each_copied_weak_contact_in_the_real_label_buffer_has_one_closed_original_Lipschitz_and_ae_cone_receipt
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let data := B.catalogue.data
    let G := data.core
    let T := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let p : G.U→Quotient T := Quotient.mk T
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := p '' (Subtype.val ⁻¹' E)
    let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    let Y : Set (Quotient T) := G.W∩closure D
    (∀ l : G.labels,l.val∈C→∃ q : Y,G.Γ q=G.i l∧(G.Γ q).val∈B.buffer)∧
    ∃ N : Set (Quotient T),IsOpen N ∧ (∀ q : Y,q.val∈N↔(G.Γ q).val∈B.buffer) ∧
      ∀ q : Y,q.val∈N→
        ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
          (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T data.τ id D Past Fut E)
          (R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T data.τ E Past Fut D e W) (L : NNReal) (a : ℝ),
          G.Γ q=W.γ q.val ∧ q.val∈W.O ∧ q.val∈e.source ∧ 0<a ∧ ball (e q.val) a⊆R.Z∧
          (∀ z∈W.J×ˢR.Z,ContDiffAt ℝ ∞ R.F.symm (R.F z)) ∧
          let u := W.h∘e.symm
          let g := actualS1NativeProductMetric (coordTensor H.g R.m) R.F
          LipschitzOnWith L u (ball (e q.val) a∩{y|R.lo y≤R.hi y}) ∧
          ∀ᵐ y ∂(volume : Measure SpaceModel).restrict (ball (e q.val) a∩(R.Z∩{y|R.lo y<R.hi y})),
            DifferentiableAt ℝ u y ∧
              ∀ v : ℝ×SpaceModel,g (u y,y) v v≤0∧g (u y,y) v (1,0)<0→0≤v.1-fderiv ℝ u y v.2 := by
  intro data G T p P E D Past Fut Y
  constructor
  · intro l L
    obtain ⟨q,Q⟩ : G.i l∈range G.Γ := G.labelGraph ▸ mem_range_self l
    have jC : (G.J l).val∈C := by rw [G.J_is_label]; exact L
    have LB : (G.i l).val∈B.buffer := B.all_retained ⟨G.J l,jC,(G.copied l).symm⟩
    exact ⟨q,Q,Q.symm ▸ LB⟩
  let A : Set Y := ((Subtype.val : G.U→G.Q)∘G.Γ) ⁻¹' B.buffer
  have AO : IsOpen A := B.buffer_open.preimage (continuous_subtype_val.comp G.ΓE.continuous)
  obtain ⟨N,No,NA⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp AO
  refine ⟨N,No,?_,?_⟩
  · intro q
    change q∈(Subtype.val : Y→Quotient T) ⁻¹' N↔q∈A
    rw [←NA]
  · intro q Q
    have QB : (G.Γ q).val∈B.buffer := by
      have h : (q∈A)=(q∈(Subtype.val : Y→Quotient T) ⁻¹' N) :=
        congrArg (fun Z : Set Y=>q∈Z) NA.symm
      exact h.mpr Q
    obtain ⟨e,_,chart⟩ := B.catalogue.atlas
    obtain ⟨i,W,O,_,qO,OW,WE,⟨R,Inv⟩,same⟩ := chart q
    have qW := OW qO
    have eq := same q qO
    have QE : q.val∈(e i).source := WE qW
    obtain ⟨y,Y',hy⟩ : q.val∈(e i).symm '' R.Z := R.Oread ▸ qW
    have yE : e i q.val=y := by rw [←hy,(e i).right_inv (R.ZE Y')]
    have xZ : e i q.val∈R.Z := yE.symm ▸ Y'
    have gap : R.lo (e i q.val)≤R.hi (e i q.val) := (R.visible q.val qW).2.mp q.property.2
    have b : (W.γ ((e i).symm (e i q.val))).val∈B.buffer := by rwa [(e i).left_inv QE,←eq]
    obtain ⟨a,a₀,az,L,Lip,AE⟩ := R.actual_same_original_native_height_has_its_local_closed_Lipschitz_and_ae_weak_conormal_without_preassigning_any_horizon_jet
      Inv B.buffer B.buffer_open B.physical (fun _ Z=>B.outside Z) B.exact_in_buffer
      (e i q.val) xZ gap b
    exact ⟨e i,W,R,L,a,eq,qW,QE,a₀,az,Inv,Lip,AE⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_each_copied_weak_contact_in_the_real_label_buffer_has_one_closed_original_Lipschitz_and_ae_cone_receipt
