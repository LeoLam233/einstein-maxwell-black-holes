import TOD4_TOD5_S1_ACTUAL_EVERY_TRUE_CLOSED_NATIVE_CONTACT_IS_A_LIMIT_OF_GENUINE_COPIED_DOC_POINTS_IN_ITS_SAME_ROOM_R4
import TOD4_TOD5_S1_ACTUAL_THE_RAW_GAMMA_WITH_ITS_TRUE_INVERSE_CATALOGUE_ALSO_OWNS_THE_EXACT_OPEN_OLD_LABEL_BUFFER_R2
import DOC_ACTUAL_PROPER_FREE_ACTION_R2
namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 14500000 in
/-- Over any actual interior old annular contact, the original
closed Γ has an open smooth spacelike room with the same
physical old-cut events. This is the unmodified donor near the
fixed end, not a second graph interpolated by hand. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_old_visible_contact_owns_one_open_old_cut_germ_with_strict_native_conormal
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
    ∀ q : Y,q.val∈interior G.W→(G.Γ q).val∈B.buffer→P (G.Γ q).val∈H.outside →
      ∃ (e : OpenPartialHomeomorph (Quotient T) SpaceModel)
        (W : ActualS1ShortClosedWeakRoom G.U G.φ G.r G.T data.τ id D Past Fut E)
        (R : ActualS1WrittenPhysicalWeakRoom H P G.V G.U G.φ G.r G.T data.τ E Past Fut D e W)
        (O : Set (Quotient T)),IsOpen O∧q.val∈O∧O⊆e.source ∧
        (∀ y : Y,y.val∈O→G.Γ y=W.γ y.val)∧
        let u := W.h∘e.symm
        ContDiffOn ℝ ∞ u (e '' O)∧
        ∀ z∈e '' O,
          z∈R.Z ∧ R.lo z<u z∧u z<R.hi z∧
          P (W.f (u z) (e.symm z))∈range H.cut.inclusion∧
          ∀ v,ChartCausal (coordTensor H.g R.m) (writtenTime H.timeDirection R.m)
            (R.F (u z,z)) (fderiv ℝ R.F (u z,z) v)→0<v.1-fderiv ℝ u z v.2 := by
  intro data G T p P E D Past Fut Y q qI qB qE
  let Qcopy : Y→G.Q := Subtype.val∘G.Γ
  have cc : Continuous Qcopy := continuous_subtype_val.comp G.ΓE.continuous
  let A := Qcopy ⁻¹' B.buffer∩(P∘Qcopy) ⁻¹' H.outside
  have Ao : IsOpen A := (B.buffer_open.preimage cc).inter
    (H.actualOutside_isOpen.preimage (B.physical.comp cc))
  obtain ⟨A',A'O,AE⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp Ao
  have qA' : q.val∈A' := by
    change q∈(Subtype.val : Y→Quotient T) ⁻¹' A'
    rw [AE]
    exact ⟨qB,qE⟩
  have back (y : Y) (Ya : y.val∈A') : (G.Γ y).val∈B.buffer∧P (G.Γ y).val∈H.outside := by
    have h : y∈A := by rw [←AE]; exact Ya
    exact h
  obtain ⟨e,_,atlas⟩ := B.catalogue.atlas
  obtain ⟨i,W,V,VO,qV,VW,WE,⟨R,_⟩,same⟩ := atlas q
  have loc (y : Y) (VY : y.val∈V) (AY : y.val∈A') :
      let z := e i y.val
      let u := W.h∘(e i).symm
      z∈R.Z∧R.lo z<u z∧u z<R.hi z∧ContDiffAt ℝ ∞ u z∧
      P (W.f (u z) ((e i).symm z))∈range H.cut.inclusion∧
      ∀ v,ChartCausal (coordTensor H.g R.m) (writtenTime H.timeDirection R.m)
        (R.F (u z,z)) (fderiv ℝ R.F (u z,z) v)→0<v.1-fderiv ℝ u z v.2 := by
    intro z u
    have yW := VW VY
    have yS := WE yW
    obtain ⟨a,A,ya⟩ : y.val∈(e i).symm '' R.Z := R.Oread ▸ yW
    have ez : z=a := by change e i y.val=a; rw [←ya,(e i).right_inv (R.ZE A)]
    have Z : z∈R.Z := ez.symm ▸ A
    have gap : R.lo z≤R.hi z := (R.visible _ yW).2.mp y.property.2
    have eq : (W.γ ((e i).symm z)).val=(G.Γ y).val := by
      change (W.γ ((e i).symm (e i y.val))).val=(G.Γ y).val
      rw [(e i).left_inv yS,same y VY]
    obtain ⟨Yb,Ye⟩ := back y AY
    obtain ⟨low,high,sm,strict⟩ :=
      R.actual_a_closed_contact_over_an_original_visible_buffer_point_is_the_true_smooth_old_section
        B.buffer B.exact_in_buffer rfl z Z gap (eq.symm ▸ Yb) (eq.symm ▸ Ye)
    have yD : y.val∈D := (R.visible _ yW).1.mpr (low.trans high)
    have uRead : u z=W.h y.val := (congrArg W.h ((e i).left_inv yS))
    have lb : W.lo y.val<W.h y.val := by rw [(R.ends y.val).1,←uRead]; exact low
    have ub : W.h y.val<W.hi y.val := by rw [(R.ends y.val).2,←uRead]; exact high
    have pOld := R.oldActive y.val ⟨yD,yW⟩ lb ub
    have Q : (e i).symm z=y.val := (e i).left_inv yS
    exact ⟨Z,low,high,sm,by rw [uRead,Q]; exact pOld,strict⟩
  have DO : IsOpen D := G.quo.isOpenMap _ ((G.D₀_open.preimage continuous_subtype_val).preimage continuous_subtype_val)
  have qD : q.val∈D := (R.visible _ (VW qV)).1.mpr
    ((loc q qV qA').2.1.trans (loc q qV qA').2.2.1)
  let O := V∩(A'∩(interior G.W∩D))
  have OO : IsOpen O := VO.inter (A'O.inter (isOpen_interior.inter DO))
  have qO : q.val∈O := ⟨qV,qA',qI,qD⟩
  have OS : O⊆(e i).source := fun _ I=>WE (VW I.1)
  have all (z : SpaceModel) (Z : z∈(e i) '' O) :
      let u := W.h∘(e i).symm
      z∈R.Z∧R.lo z<u z∧u z<R.hi z∧ContDiffAt ℝ ∞ u z∧
      P (W.f (u z) ((e i).symm z))∈range H.cut.inclusion∧
      ∀ v,ChartCausal (coordTensor H.g R.m) (writtenTime H.timeDirection R.m)
        (R.F (u z,z)) (fderiv ℝ R.F (u z,z) v)→0<v.1-fderiv ℝ u z v.2 := by
    obtain ⟨y,yO,rfl⟩ := Z
    exact loc ⟨y,interior_subset yO.2.2.1,subset_closure yO.2.2.2⟩ yO.1 yO.2.1
  exact ⟨e i,W,R,O,OO,qO,OS,fun y Y=>same y Y.1,
    (fun z Z=>(all z Z).2.2.2.1.contDiffWithinAt),
    fun z Z=>⟨(all z Z).1,(all z Z).2.1,(all z Z).2.2.1,(all z Z).2.2.2.2⟩⟩

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_same_old_visible_contact_owns_one_open_old_cut_germ_with_strict_native_conormal
