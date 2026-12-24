import TOD4_S1_ACTUAL_SMOOTH_CUT_CORNER_MAX_EDGE_AND_FINITE_COMPONENTS_R2
import TOD4_TOD5_S1_ACTUAL_THE_DISTINGUISHED_NATIVE_SMOOTHED_SECTION_HAS_ITS_OWN_ENTIRE_FINITE_SEPARATED_EDGE_WITH_NO_REPLACEMENT_OF_THE_CUT_R8
import TOD4_TOD5_S1_ACTUAL_THE_ONE_C30R_CLOCKED_GAMMA_FINISHES_ITS_OWN_SMOOTH_SIGNED_HEIGHT_IN_THE_ORIGINAL_FITTED_ATLAS_R11
import TOD4_TOD5_S1_ACTUAL_THE_CLOCKED_GAMMA_PAYS_ITS_COMPACT_TWO_SIGNED_RIMS_AND_THE_OPEN_SMOOTH_OLD_TRANSITION_WITHOUT_ANY_NEW_GRAPH_R5
import TOD4_TOD5_S1_ACTUAL_THE_UNMODIFIED_OLD_CUT_OUTSIDE_ITS_TRUE_WORKING_BAND_CANNOT_CREATE_ANOTHER_FINITE_LABEL_R3
import TOD4_TOD5_S1_ACTUAL_EVERY_TRUE_COMPACT_SMOOTHING_BAND_LEAVES_ONE_WHOLE_ORIGINAL_FAR_TAIL_AND_COMPACT_OLD_REMAINDER_R4
import TOD4_TOD5_S1_ACTUAL_RAW_H_GIVES_ONE_ORIGINAL_COMPACT_GAMMA_ACROSS_ITS_NEW_RIM_WITH_ALL_TRUE_SECOND_CLOCK_SOURCES_R2

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Transport only the displayed point of the same physical face.
The underlying spacetime defining function is literally unchanged. -/
private theorem actualS1_transport_the_native_face_to_its_equal_physical_point_keeps_its_exact_rho
    (H : ClassificationInput (M:=M) (S:=S)) {p p' : M} {t : ℝ} {y : SpaceModel}
    (A : ActualS1NativeTerminalFinitePhysicalFace H p t y) (e : p=p') :
    ((e ▸ A : ActualS1NativeTerminalFinitePhysicalFace H p' t y).rho)=A.rho := by
  cases e
  rfl

/-- The completed raw geometric section: the end is the original far
tail and the compact finite boundary is in the original separated space. -/
def ActualS1CompleteOriginalSmoothSectionWithItsOwnFiniteLabels
    (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
    ∃ (T : ℝ) (Tail S₁ P₁ F₁ : Set H.outside),H.R<T∧
      Tail=(Subtype.val : H.outside→M) ⁻¹' endTail H.selectedEnd.ι T∧
      Tail⊆S₁∧IsPreconnected S₁∧IsClosed S₁∧IsOpen P₁∧IsOpen F₁∧
      (∀ a b : H.outside,a∈S₁→b∈S₁→CausalIn H.g H.timeDirection H.outside a b→a=b)∧
      IsCompact (closure (actualS1OriginalInteriorLabels H (S₁\Tail)))∧
      (∀ z∈S₁,ActualS1LocalPhysicalSideClock H P₁ F₁ z)∧
      (∀ z∈S₁,ActualS1CoorientedInteriorPhysicalGerm H S₁ z)∧
      let Δ := closure (actualS1OriginalInteriorLabels H S₁)∩
        (OriginalExteriorSideGerm.point ⁻¹' H.outsideᶜ)
      IsCompact Δ∧(range (connectedComponentIn (univ : Set Δ))).Finite∧
      ∀ l∈Δ,∃ (t : ℝ) (y : SpaceModel)
        (A : ActualS1NativeTerminalFinitePhysicalFace H l.point t y),
        ∃ V U : Set M,IsOpen V∧V⊆H.outside∧l.germ=𝓝[V] l.point∧IsOpen U∧l.point∈U∧
          (let W := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V
           IsOpen W∧l∈W∧IsPreconnected (W∩Δ)) ∧
          ∀ u : H.outside,u.val∈U∩V→(u∈S₁↔A.rho u.val=0)

set_option maxHeartbeats 72000000 in
/-- The original marked cofinal cut constructs a single distinguished
closed acausal smooth-sided section. Its physical tail is the genuine
unchanged selected asymptotically flat tail. Every actual separated
finite label comes from the *same* smooth graph in the working band
and has that graph's smooth defining function and physical positive
future-null derivative. In particular, neither the unchanged segment
outside the band nor the two artificial displaced rims can introduce
an additional finite label. -/
theorem ClassificationInput.actualS1_the_raw_original_marked_cut_produces_its_one_distinguished_acausal_section_with_true_finite_defining_germs_and_open_smooth_interior
    (H : ClassificationInput (M:=M) (S:=S))
    (core : H.OriginalMarkedCofinalCore) (z₀ : H.FarLabel) :
    ActualS1CompleteOriginalSmoothSectionWithItsOwnFiniteLabels H := by
  unfold ActualS1CompleteOriginalSmoothSectionWithItsOwnFiniteLabels
  classical
  let x := H.actualTailCut z₀
  obtain ⟨sides⟩ := H.actualS1_choose_retained_native_old_cut_sides x.val x.property
  have exactCore := (H.original_marked_cofinal_core_iff_exact_disjoint_cover).mp core
  obtain ⟨r₀,_,raw⟩ := H.actualS1_raw_original_retained_cut_gives_one_true_extended_weak_graph_across_its_clocked_artificial_rim_with_native_sources
    x sides exactCore
  obtain ⟨r₁,_,rim⟩ :=
    ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_its_own_clocked_compact_gamma_pays_both_rim_signs_and_the_true_open_annular_transition (x:=x) (sides:=sides) core
  obtain ⟨r₂,_,noOld⟩ :=
    ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_unchanged_old_cut_outside_the_same_working_band_has_no_finite_original_labelled_limit
      H x sides
  obtain ⟨b,_,closedFar⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  let R := max (max (max r₀ r₁) r₂) (max H.R ‖z₀.val‖)+1
  have leM : max (max (max r₀ r₁) r₂) (max H.R ‖z₀.val‖)≤R := by dsimp only [R]; linarith
  have R₃ : max (max r₀ r₁) r₂≤R := (le_max_left _ _).trans leM
  have R₀ : r₀≤R := (le_max_left _ _).trans ((le_max_left _ _).trans R₃)
  have R₁ : r₁≤R := (le_max_right _ _).trans ((le_max_left _ _).trans R₃)
  have R₂ : r₂≤R := (le_max_right _ _).trans R₃
  have Rfar : H.R<R := by
    have A : H.R≤max (max (max r₀ r₁) r₂) (max H.R ‖z₀.val‖) :=
      (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [R]
    linarith only [A]
  have Rcoord : ‖z₀.val‖≤R := (le_max_right _ _).trans ((le_max_right _ _).trans leM)
  let s := (H.R+R)/2
  have sH : H.R<s := by dsimp only [s]; linarith only [Rfar]
  have sR : s<R := by dsimp only [s]; linarith only [Rfar]
  obtain ⟨B,L,L',LC,LW,old,L'C,collar,stay,buffer,second⟩ := raw R R₀
  let G := B.catalogue.data.core
  let Q := B.s1q
  let _ : T2Space Q := G.baseT2
  let P := B.s1physical
  let E := B.s1E
  let Y := B.s1Y
  let Far := H.selectedEnd.ι '' {w : SpaceModel|R≤‖w‖}
  let C := H.actualS1SelectedTruncatedOldClosure x R
  obtain ⟨eps,_,_,_,ann⟩ := H.actualS1_the_exact_selected_far_old_component_and_native_truncation_keep_all_its_own_radial_annuli z₀
  have retained : eps z₀∈C := ann R Rfar.le z₀ Rcoord
  let l₀ : G.labels := ⟨eps z₀,G.labelRetainsOldCut retained⟩
  obtain ⟨y₀,yg⟩ : G.i l₀∈range G.Γ := G.labelGraph ▸ mem_range_self l₀
  have yL : y₀.val∈L := by rw [←G.Γp y₀,yg]; exact interior_subset (old l₀ retained)
  have LN : (L∩Y : Set Q).Nonempty := ⟨y₀.val,yL,y₀.property⟩
  obtain ⟨K,_,τ₂,J,A,m,U,Rp,Rf,KC,LK,KL',_,fixedC,_,_,_,ven,fixedOld,_,clock,RpC,RfC,_,bad,small,
    past,future,frontierRead,allClocks,charts,SM,prices⟩ :=
    rim R R₁ s sH sR B L L' LC L'C LW collar stay buffer old (second s sH sR)
  let K₀ : Set Y := Subtype.val ⁻¹' K
  let Fixed : Set Y := K₀∩(fun y=>P (G.Γ y).val) ⁻¹' Far
  let Lfixed : Set Y := Fixed∩((Subtype.val : Y→Q) ⁻¹' L)
  have Lfc : IsCompact Lfixed := fixedC.inter_right (LC.isClosed.preimage continuous_subtype_val)
  have fix (y : Y) (F : y∈Lfixed) : y.val∈L∧P (G.Γ y).val∈H.outside :=
    ⟨F.2,((ven y).mp (fixedOld F.1)).2.2⟩
  have Ki : K⊆interior G.W := KL'.trans (interior_subset.trans stay)
  let V₀ := interior L
  let V₁ := interior K
  have Lcl : closure V₀⊆L := closure_minimal interior_subset LC.isClosed
  have complete := B.actual_its_fitted_true_smooth_cut_owns_the_selected_finite_side_and_connected_edge_and_all_open_smooth_interior_rooms
  unfold ActualS1FittedNativeTerminalWithSeparatedEdgeAndSmoothInterior at complete
  obtain ⟨ρ,ρp,Aopen,β,t,lift,_,_,_,_,_,pocket,Lcap,Lcc,Wcap,finish⟩ :=
    complete y₀.val K V₀ V₁ KC (Ki.trans interior_subset) isOpen_interior isOpen_interior
      (Lcl.trans LK) interior_subset (fun q Q=>buffer q (interior_subset (KL' Q)))
  let W : Set H.outside :=
    {v|∃ Z : v∈Aopen,(β ⟨v,Z⟩).val∈V₀ ∧ |t ⟨v,Z⟩-B.s1old (β ⟨v,Z⟩)|<ρ}
  have rp : ∀ y∈Rp,y.val∈L∧P (G.Γ y).val∉H.outside := by
    intro y Yp
    exact ⟨small (Or.inl Yp),(bad (Or.inl Yp)).2⟩
  have rf : ∀ y∈Rf,y.val∈L∧P (G.Γ y).val∉H.outside := by
    intro y Yf
    exact ⟨small (Or.inr Yf),(bad (Or.inr Yf)).2⟩
  have smoothOriginal := B.actual_its_same_original_clocked_gamma_has_one_smooth_height_with_strict_open_smooth_receivers_and_both_artificial_rim_signs
  unfold ActualS1RawCatalogueWithOriginalOpenLabelBuffer.ActualS1ClockedOriginalGammaSmoothHeightWithOpenReceiversContract at smoothOriginal
  obtain ⟨height,heightC,acc,up,down,keptEq,geom⟩ :=
    smoothOriginal K L KC LC LK Ki LN (fun q Q=>buffer q (interior_subset (KL' Q))) Lfixed Rp Rf Lfc RpC RfC
      fix rp rf J A m U τ₂ charts SM prices allClocks clock
      (fun y Y=>(past y Y).1) (fun y Y=>(future y Y).1) ρ ρp
  have rimPrice (y : Y) (_ : y.val∈K) (yf : y.val∈frontier V₀) :
      (∃ l : G.labels,G.i l=G.Γ y∧l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.past∧B.s1old y<height y) ∨
      (∃ l : G.labels,G.i l=G.Γ y∧l.val∈actualS1OriginalLabelledOldSideBand H x.val sides.future∧height y<B.s1old y) ∨
      (height=ᶠ[𝓝 y]B.s1old)∧P (G.Γ y).val∈H.outside := by
    rcases frontierRead y yf with h|h|h
    · have A : y∈Lfixed := ⟨h,Lcl yf.1⟩
      exact Or.inr (Or.inr ⟨keptEq y A,(fix y A).2⟩)
    · obtain ⟨_,l,E,P⟩ := past y h
      exact Or.inl ⟨l,E,P,up y h⟩
    · obtain ⟨_,l,E,F⟩ := future y h
      exact Or.inr (Or.inl ⟨l,E,F,down y h⟩)
  obtain ⟨r,rH,Tail,t₀,Kold,T₀,Tc,Kc,tail,TO,avoid,oldK⟩ :=
    H.actualS1_its_one_compact_physical_smoothing_band_leaves_a_true_far_old_tail_with_compact_original_remainder
      core z₀ Lcap Lcc b
  have sep : Disjoint Tail W := Set.disjoint_left.mpr (fun z Z Wz=>avoid z Z (Wcap z Wz))
  obtain ⟨G',P₁,F₁,_,Po,Fo,_,_,_,outside,S₁c,Tin,aca,cc,clocks,smooth,label,_,lp,all,finite⟩ :=
    finish Tail t₀ T₀ Tc TO sep Kold Kc oldK height heightC
      (fun y Y=>acc y (Lcl Y)) rimPrice (fun y Y=>geom y (Lcl Y))
  let S₁ := connectedComponentIn G' t₀
  let Δ := closure (actualS1OriginalInteriorLabels H S₁)∩(OriginalExteriorSideGerm.point ⁻¹' H.outsideᶜ)
  have tailFar : Tail⊆(Subtype.val : H.outside→M) ⁻¹'
      (H.selectedEnd.ι '' {u : SpaceModel|r≤‖u‖}) := by
    intro q Q
    have qTail : q∈(Subtype.val : H.outside→M) ⁻¹' endTail H.selectedEnd.ι r := by
      rw [←tail]
      exact Q
    change q.val∈endTail H.selectedEnd.ι r at qTail
    obtain ⟨u,U,E⟩ := qTail
    exact ⟨u,(show r<‖u‖ from U).le,E⟩
  have tailClosure :
      closure (actualS1OriginalInteriorLabels H Tail)⊆
        OriginalExteriorSideGerm.point ⁻¹' (H.selectedEnd.ι '' {u : SpaceModel|r≤‖u‖}) := by
    apply closure_minimal _ ((closedFar r ((le_max_left _ _).trans rH.le)).preimage OriginalExteriorSideGerm.point_continuous)
    rintro l ⟨q,Q,E⟩
    change l.point∈H.selectedEnd.ι '' {u : SpaceModel|r≤‖u‖}
    rw [←E]
    exact tailFar Q
  have noEndTail (l : ActualS1OriginalLabel H) (L : l∈closure (actualS1OriginalInteriorLabels H Tail)) :
      l.point∈H.outside := by
    obtain ⟨u,U,E⟩ := tailClosure L
    rw [←E]
    exact H.saturation_inside ⟨0,H.selectedEnd.ι u,⟨u,((le_max_right _ _).trans_lt rH).trans_le U,rfl⟩,H.flow.zero _⟩
  have noEndOld (l : ActualS1OriginalLabel H)
      (L : l∈closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val\W))) :
      l.point∈H.outside := noOld R R₂ B V₀ old W pocket l L
  have outsideOld : S₁\W⊆H.cutComponent x.val\W :=
    fun z Z=>⟨(outside z Z.2).mp (connectedComponentIn_subset G' t₀ Z.1),Z.2⟩
  have splitLabel (A B : Set H.outside) (L : Set H.outside) (cover : L⊆A∪B) :
      closure (actualS1OriginalInteriorLabels H L)⊆
        closure (actualS1OriginalInteriorLabels H A)∪closure (actualS1OriginalInteriorLabels H B) := by
    rw [←closure_union]
    apply closure_mono
    rintro l ⟨q,Q,E⟩
    exact (cover Q).elim (fun Aq=>Or.inl ⟨q,Aq,E⟩) (fun Bq=>Or.inr ⟨q,Bq,E⟩)
  have keepBand (l : ActualS1OriginalLabel H) (L : l∈Δ) :
      l∈closure (actualS1OriginalInteriorLabels H (S₁∩W)) := by
    have inc : S₁⊆(S₁∩W)∪(H.cutComponent x.val\W) := by
      intro z Z
      by_cases A : z∈W
      · exact Or.inl ⟨Z,A⟩
      · exact Or.inr (outsideOld ⟨Z,A⟩)
    exact (splitLabel _ _ _ inc L.1).resolve_right (fun H=>L.2 (noEndOld l H))
  have keepCompact : Δ⊆closure (actualS1OriginalInteriorLabels H (S₁\Tail)) := by
    intro l L
    have inc : S₁⊆(S₁\Tail)∪Tail := by
      intro z Z
      by_cases A : z∈Tail
      · exact Or.inr A
      · exact Or.inl ⟨Z,A⟩
    exact (splitLabel _ _ _ inc L.1).resolve_right (fun H=>L.2 (noEndTail l H))
  have Δc : IsCompact Δ := cc.of_isClosed_subset
    (isClosed_closure.inter (H.actualOutside_isOpen.isClosed_compl.preimage OriginalExteriorSideGerm.point_continuous))
    keepCompact
  have contacts (l : ActualS1OriginalLabel H) (L : l∈Δ) :
      ∃ (t : ℝ) (y : SpaceModel) (A : ActualS1NativeTerminalFinitePhysicalFace H l.point t y),
      ∃ V U : Set M,IsOpen V∧V⊆H.outside∧l.germ=𝓝[V] l.point∧IsOpen U∧l.point∈U∧
        (let W := OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels H.outside) U V
         IsOpen W∧l∈W∧IsPreconnected (W∩Δ)) ∧
        ∀ u : H.outside,u.val∈U∩V→(u∈S₁↔A.rho u.val=0) := by
    have rng : l∈range (Subtype.val∘label) := by rw [all]; exact keepBand l L
    obtain ⟨q,Q⟩ := rng
    have same : (label q).val=l := Q
    have point : P q.val=l.point := (lp q).2.symm.trans (congrArg OriginalExteriorSideGerm.point same)
    obtain ⟨_,y,e,_,_,_,_,_,_,A,_,exactSide⟩ := finite q
    have nonE : q.val∉E := fun E=>L.2 (point ▸ B.outside E)
    let face : ActualS1NativeTerminalFinitePhysicalFace H l.point (height y) (e y.val) := point ▸ A
    have faceEq : face.rho=A.rho :=
      actualS1_transport_the_native_face_to_its_equal_physical_point_keeps_its_exact_rho H A point
    refine ⟨height y,e y.val,face,?_⟩
    rw [faceEq]
    exact same ▸ exactSide nonE
  have Fin : (range (connectedComponentIn (univ : Set Δ))).Finite := by
    apply actualS1_original_compact_edge_has_finitely_many_same_components Δ Δc
    intro l
    obtain ⟨_,_,_,V,U,_,_,_,_,_,⟨WinO,lW,pc⟩,_⟩ := contacts l.val l.property
    let Win : Set (ActualS1OriginalLabel H) := OriginalExteriorSideGerm.sideWindow U V
    let N : Set Δ := (Subtype.val : Δ→ActualS1OriginalLabel H) ⁻¹' Win
    let Local : Set (ActualS1OriginalLabel H) := Win∩Δ
    let step (u : Local) : Δ := ⟨u.val,u.property.2⟩
    have SC : Continuous step := continuous_subtype_val.subtype_mk _
    let _ : PreconnectedSpace Local :=
      isPreconnected_iff_preconnectedSpace.mp pc
    have NR : range step=N := by
      ext u
      constructor
      · rintro ⟨u,rfl⟩
        exact u.property.1
      · intro U'
        exact ⟨⟨u.val,U',u.property⟩,Subtype.ext rfl⟩
    exact ⟨N,WinO.preimage continuous_subtype_val,lW,NR ▸ isPreconnected_range SC⟩
  exact ⟨r,Tail,S₁,P₁,F₁,(le_max_right _ _).trans_lt rH,tail,Tin,isPreconnected_connectedComponentIn,
    S₁c,Po,Fo,aca,cc,clocks,smooth,Δc,Fin,contacts⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_the_raw_original_marked_cut_produces_its_one_distinguished_acausal_section_with_true_finite_defining_germs_and_open_smooth_interior
