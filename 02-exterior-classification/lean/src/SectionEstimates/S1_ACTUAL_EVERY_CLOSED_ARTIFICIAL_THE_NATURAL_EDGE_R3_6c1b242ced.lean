import TOD4_TOD5_S1_ACTUAL_THE_ACTUAL_ARTIFICIAL_RIM_LABEL_FORCES_ITS_OWN_NATIVE_ENDPOINT_WITHOUT_AN_INDEPENDENT_SIDE_LIMIT_R4
namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 11700000 in
/-- On the artificial rim the existing old signed label identifies
the actual active upper or lower height. At a simultaneous natural
edge the real visible gap has collapsed; the bounds of that same
weak section force both endpoint heights. No independent limiting
rim function and no choice of a side at the collapsed fibre. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_full_closed_rim_uses_its_own_native_height_as_the_correct_endpoint_even_at_the_natural_edge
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
      (_qW : q.val∈W.O) (_qE : q.val∈e.source)
      (_same : G.Γ q=W.γ q.val) (l : G.labels) (_lG : G.i l=G.Γ q),
      (l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past→W.h q.val=W.hi q.val)∧
      (l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future→W.h q.val=W.lo q.val) := by
  intro G S m P E D Past Fut q e W R qW qE same l lG
  by_cases Q : q.val∈D
  · exact B.actual_old_artificial_rim_label_pins_the_weak_height_to_its_own_endpoint_in_every_real_working_chart
      q e W R Q qW qE same l lG
  let z := e q.val
  obtain ⟨y,Y,eq⟩ : q.val∈e.symm '' R.Z := R.Oread ▸ qW
  have eZ : z=y := by change e q.val=y; rw [←eq,e.right_inv (R.ZE Y)]
  have Z : z∈R.Z := eZ.symm ▸ Y
  have a : R.lo z≤R.hi z := (R.visible _ qW).2.mp q.property.2
  have neg : ¬R.lo z<R.hi z := fun E=>(Q ((R.visible _ qW).1.mpr E)).elim
  have equal : R.lo z=R.hi z := a.antisymm (le_of_not_gt neg)
  obtain ⟨_,_,_,bounds,_⟩ := R.actual_same_native_closed_height_pays_its_exact_endpoint_bounds_and_nearby_physical_product
  have H := bounds z ⟨Z,a⟩
  have root : (W.h∘e.symm) z=R.hi z := H.2.antisymm (equal ▸ H.1)
  have origH : (W.h∘e.symm) z=W.h q.val := congrArg W.h (e.left_inv qE)
  obtain ⟨lo,hi⟩ := R.ends q.val
  have hi' : W.h q.val=W.hi q.val := origH.symm.trans (root.trans hi.symm)
  have lo' : W.h q.val=W.lo q.val := origH.symm.trans ((root.trans equal.symm).trans lo.symm)
  exact ⟨fun _=>hi',fun _=>lo'⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_full_closed_rim_uses_its_own_native_height_as_the_correct_endpoint_even_at_the_natural_edge
