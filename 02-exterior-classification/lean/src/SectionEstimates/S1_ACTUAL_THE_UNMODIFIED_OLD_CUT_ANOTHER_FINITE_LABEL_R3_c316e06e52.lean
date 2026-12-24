import TOD4_TOD5_S1_ACTUAL_THE_RAW_GAMMA_WITH_ITS_TRUE_INVERSE_CATALOGUE_ALSO_OWNS_THE_EXACT_OPEN_OLD_LABEL_BUFFER_R2
import TOD4_TOD5_S1_ACTUAL_EVERY_TRUE_CLOSED_NATIVE_CONTACT_IS_A_LIMIT_OF_GENUINE_COPIED_DOC_POINTS_IN_ITS_SAME_ROOM_R4
import TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {x : H.cutInExterior}
  {sides : ActualS1RetainedOriginalSides H x.val}

set_option maxHeartbeats 17000000 in
/-- Any separated finite endpoint of a limit of the original old cut
is already in the small native core. All old cut points sufficiently
close in that *labelled* germ lie in the new cut's working band.
Consequently the unmodified part outside the actual working band
cannot create another separated finite face. -/
theorem ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_unchanged_old_cut_outside_the_same_working_band_has_no_finite_original_labelled_limit
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior) (sides : ActualS1RetainedOriginalSides H x.val) :
    ∃ R₀>H.R,∀ R≥R₀,
      let C := H.actualS1SelectedTruncatedOldClosure x R
      ∀ B : ActualS1RawCatalogueWithOriginalOpenLabelBuffer H x sides C,
      let G := B.catalogue.data.core
      let Q := Quotient (actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T)
      let p : G.U→Q := Quotient.mk (actualS1ShortLocalFlowSetoid G.U G.φ G.r G.T)
      let P := G.π∘(Subtype.val : G.Q→M)
      let E := (Subtype.val : G.Q→M) ⁻¹' G.D₀
      let Y : Set Q := G.W∩closure (p '' (Subtype.val ⁻¹' E))
      ∀ V : Set Q,
      (∀ l : G.labels,l.val∈C→p (G.i l)∈V) →
      ∀ W : Set H.outside,
      (∀ y : Y,y.val∈V→∀ E' : (G.Γ y).val∈E,
        (⟨P (G.Γ y).val,B.outside E'⟩ : H.outside)∈W) →
      ∀ l∈closure (actualS1OriginalInteriorLabels H (H.cutComponent x.val\W)),
        l.point∈H.outside := by
  classical
  obtain ⟨b,bH,cl⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  refine ⟨b,bH,?_⟩
  intro R RR C B G Q p P E Y V coreV W pocket l hl
  have RH := bH.trans_le RR
  let Far : Set M := H.selectedEnd.ι '' {u : SpaceModel|R≤‖u‖}
  have FarD : Far⊆H.outside := by
    rintro _ ⟨u,U,rfl⟩
    exact H.saturation_inside ⟨0,H.selectedEnd.ι u,⟨u,RH.trans_le U,rfl⟩,H.flow.zero _⟩
  by_contra notD
  have lf : l.point∉Far := fun F=>notD (FarD F)
  have Eo : IsOpen ((OriginalExteriorSideGerm.point ⁻¹' Far)ᶜ : Set (ActualS1OriginalLabel H)) :=
    ((cl R RR).preimage OriginalExteriorSideGerm.point_continuous).isOpen_compl
  obtain ⟨m,mF,⟨z,zS,zE⟩⟩ := mem_closure_iff_nhds.mp hl _ (Eo.mem_nhds lf)
  have mC : m∈C := by
    apply subset_closure
    refine ⟨⟨z,zS.1,zE.symm⟩,?_⟩
    rintro ⟨u,U,E⟩
    exact mF ⟨u,(show R<‖u‖ from U).le,E⟩
  let j : G.labels := ⟨m,G.labelRetainsOldCut mC⟩
  obtain ⟨y,was⟩ : G.i j∈range G.Γ := G.labelGraph ▸ mem_range_self j
  have qV : y.val∈V := by
    rw [←G.Γp y,was]
    exact coreV j mC
  have proj : P (G.Γ y).val=m.point := by rw [was]; exact G.trueProjection j
  have loc := B.catalogue.data.germs y
  obtain ⟨e,U,N,_,yN,NW,⟨R'⟩,G'⟩ := loc
  have yW := NW yN
  obtain ⟨ξ,ξZ,Yξ⟩ : y.val∈e.symm '' R'.Z := R'.Oread ▸ yW
  have back : e y.val=ξ := by rw [←Yξ,e.right_inv (R'.ZE ξZ)]
  have gap : R'.lo ξ≤R'.hi ξ := by
    rw [←back]
    exact (R'.visible _ yW).2.mp y.property.2
  have clE := R'.actual_same_closed_height_is_in_the_closure_of_its_unchanged_copied_exterior ξ ξZ gap
  have Γcl : (G.Γ y).val∈closure E := by
    rw [G' y yN,←Yξ]
    exact clE
  have Jc : (G.J j).val∈C := by rw [G.J_is_label]; exact mC
  have inB : (G.Γ y).val∈B.buffer := by
    rw [was]
    exact B.all_retained ⟨G.J j,Jc,(G.copied j).symm⟩
  have PD : P (G.Γ y).val∈H.outside := by
    rw [proj,zE.symm]
    exact z.property
  have into : (G.Γ y).val∈E := B.exact_in_buffer _ ⟨inB,Γcl⟩ PD
  have ZP : (⟨P (G.Γ y).val,B.outside into⟩ : H.outside)=z :=
    Subtype.ext (proj.trans zE.symm)
  exact zS.2 (ZP ▸ pocket y qV into)

end
end EMClassification
#print axioms EMClassification.ActualS1RawCatalogueWithOriginalOpenLabelBuffer.actual_the_unchanged_old_cut_outside_the_same_working_band_has_no_finite_original_labelled_limit
