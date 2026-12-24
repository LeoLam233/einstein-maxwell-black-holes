import TOD4_TOD5_S1_ACTUAL_THE_TRUE_BUFFERED_LABEL_GERM_PAYS_THE_ORIGINAL_DOC_SIDE_OF_ALL_NEARBY_COPIED_FIBRE_POINTS_R2
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_RELATIVE_NATIVE_BAND_MOVES_THE_EXACT_CONTACT_LABEL_CONTINUOUSLY_NOT_JUST_ITS_PHYSICAL_PROJECTION_R2
namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 12500000 in
/-- On an actual positive-gap fibre of the retained label
section, an original past-band contact forces the weak
height to be its own upper endpoint, and an original
future-band contact forces the lower endpoint. This uses
the true copied label and the continuity of the actual
short arc, not a separate visibility or endpoint-limit
premise. Empty visible gaps have no DOC fibre to test. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_old_artificial_rim_label_pins_the_weak_height_to_its_own_endpoint_in_every_real_working_chart
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
    {sides : ActualS1RetainedOriginalSides H x.val} {C : Set (ActualS1OriginalLabel H)}
    (B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C) :
    let G := B.catalogue.data.core
    let S := actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T
    let m : G.U→Quotient S := Quotient.mk S
    let P := G.π∘(Subtype.val : G.Q→M)
    let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
    let D := m '' (Subtype.val ⁻¹' E)
    let Past := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let Fut := P ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    ∀ (q : (G.W∩closure D : Set (Quotient S))),
    ∀ (e : OpenPartialHomeomorph (Quotient S) SpaceModel)
      (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T B.catalogue.data.τ id D Past Fut E)
      (_R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T B.catalogue.data.τ E Past Fut D e W)
      (_qD : q.val∈D) (_qW : q.val∈W.O) (_qE : q.val∈e.source)
      (_same : G.Γ q=W.γ q.val) (l : G.labels) (_lG : G.i l=G.Γ q),
      (l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past→W.h q.val=W.hi q.val)∧
      (l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future→W.h q.val=W.lo q.val) := by
  intro G S m P E D Past Fut q e W R qD qW qE same l lG
  let x₀ := e q.val
  let s := W.h q.val
  let lo := W.lo q.val
  let hi := W.hi q.val
  let η := fun t : ℝ=>W.f t q.val
  let Vp := (Subtype.val : H.outside→M) '' sides.past
  let Vf := (Subtype.val : H.outside→M) '' sides.future
  have DF : Disjoint Vp Vf := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,UP,rfl⟩ ⟨v,VF,ev⟩
    have L : v=u := Subtype.ext ev
    exact Set.disjoint_left.mp sides.disjoint UP (L ▸ VF)
  have Rq : e.symm x₀=q.val := e.left_inv qE
  obtain ⟨y,yZ,hy⟩ : q.val∈e.symm '' R.Z := R.Oread ▸ qW
  have xx : x₀=y := by change e q.val=y; rw [←hy,e.right_inv (R.ZE yZ)]
  have X : x₀∈R.Z := xx.symm ▸ yZ
  have Gp : R.lo x₀<R.hi x₀ := (R.visible _ qW).1.mp qD
  have Xvis : x₀∈R.Z∩{y|R.lo y≤R.hi y} := ⟨X,Gp.le⟩
  have sJ : s∈W.J := R.heightInClock _ ⟨q.property.2,qW⟩
  have ηC : ContinuousAt η s := by
    have band :=
      R.actual_native_relative_band_across_its_own_closed_visible_screen_has_continuous_exact_labels.1
    have ηJ : ContinuousOn η W.J := by
      apply (band.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t T=>show (t,x₀)∈W.J×ˢ(R.Z∩{y|R.lo y≤R.hi y}) from ⟨T,Xvis⟩)).congr
      intro t _; change W.f t q.val=W.f t (e.symm x₀); rw [Rq]
    exact ηJ.continuousAt (W.Jo.mem_nhds sJ)
  have L : η s=(G.i l).val :=
    ((W.contact _ ⟨q.property.2,qW⟩).1).symm.trans
      (congrArg (fun u : G.U=>u.val) (same.symm.trans lG.symm))
  have old := W.positive q.val ⟨qD,qW⟩
  constructor
  · intro label
    have N := B.actual_old_side_filter_on_a_true_retained_contact_read_by_a_continuous_copy_gives_the_original_side_of_all_nearby_DOC_points
      η s ηC l L sides.past sides.past_open label
    by_contra h
    have sh : s<hi := lt_of_le_of_ne old.2.2.1.2 h
    have near : ∀ᶠ t in 𝓝[>] s,η t∈E→P (η t)∈Vp := N.filter_mono nhdsWithin_le_nhds
    have b : ∀ᶠ t in 𝓝[>] s,t<hi := (show ∀ᶠ t in 𝓝 s,t<hi from Iio_mem_nhds sh).filter_mono nhdsWithin_le_nhds
    have j : ∀ᶠ t in 𝓝[>] s,t∈W.J := (W.Jo.eventually_mem sJ).filter_mono nhdsWithin_le_nhds
    have a : ∀ᶠ t in 𝓝[>] s,s<t := self_mem_nhdsWithin
    obtain ⟨t,T,Bt,Jt,At⟩ := (near.and (b.and (j.and a))).exists
    have Gt : t∈Ioo lo hi := ⟨old.2.2.1.1.trans_lt At,Bt⟩
    have eT : η t∈E := (old.2.1 t Jt).mp Gt
    exact Set.disjoint_left.mp DF (T eT) (old.2.2.2.2 t Gt At)
  · intro label
    have N := B.actual_old_side_filter_on_a_true_retained_contact_read_by_a_continuous_copy_gives_the_original_side_of_all_nearby_DOC_points
      η s ηC l L sides.future sides.future_open label
    by_contra h
    have ls : lo<s := lt_of_le_of_ne old.2.2.1.1 (fun J=>h J.symm)
    have near : ∀ᶠ t in 𝓝[<] s,η t∈E→P (η t)∈Vf := N.filter_mono nhdsWithin_le_nhds
    have b : ∀ᶠ t in 𝓝[<] s,lo<t := (show ∀ᶠ t in 𝓝 s,lo<t from Ioi_mem_nhds ls).filter_mono nhdsWithin_le_nhds
    have j : ∀ᶠ t in 𝓝[<] s,t∈W.J := (W.Jo.eventually_mem sJ).filter_mono nhdsWithin_le_nhds
    have a : ∀ᶠ t in 𝓝[<] s,t<s := self_mem_nhdsWithin
    obtain ⟨t,T,Bt,Jt,At⟩ := (near.and (b.and (j.and a))).exists
    have Gt : t∈Ioo lo hi := ⟨Bt,At.trans_le old.2.2.1.2⟩
    have eT : η t∈E := (old.2.1 t Jt).mp Gt
    exact Set.disjoint_left.mp DF (old.2.2.2.1 t Gt At) (T eT)
end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_old_artificial_rim_label_pins_the_weak_height_to_its_own_endpoint_in_every_real_working_chart
