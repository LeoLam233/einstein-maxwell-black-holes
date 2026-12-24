import TOD4_TOD5_S1_ACTUAL_MISSING_ITS_OWN_LABELLED_OLD_CUT_CLOSURE_FORCES_ONE_TRUE_OPEN_SIGN_BAND_R5
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_SEPARATED_PROPER_PROJECTION_SUPPLIES_COMPACT_LABEL_BUFFERS_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Any compact artificial rim missing the *separated* old cut
has two open disjoint sign neighbourhoods and compact closed
buffers relative to the same compact weak support. No smooth
rim and no distinction between the ambient projections of
the two signs is needed. -/
theorem ClassificationInput.actualS1_same_artificial_rim_has_two_compact_distinct_original_sign_bands
    (H : ClassificationInput (M:=M) (S:=S)) (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a)
    (C R : Set (ActualS1OriginalLabel H)) (Cc : IsCompact C) (Rc : IsCompact R)
    (RC : R⊆C) (miss : R⊆(closure (actualS1OriginalInteriorLabels H (H.cutComponent a)))ᶜ) :
    let P := actualS1OriginalLabelledOldSideBand H a S0.past
    let F := actualS1OriginalLabelledOldSideBand H a S0.future
    ∃ (UP UF AP AF : Set (ActualS1OriginalLabel H)),
      IsOpen UP ∧ IsOpen UF ∧ IsCompact AP ∧ IsCompact AF ∧ Disjoint AP AF ∧
      R∩P⊆UP ∧ R∩F⊆UF ∧ C∩UP⊆AP ∧ C∩UF⊆AF ∧ AP⊆C∩P ∧ AF⊆C∩F ∧
      R∩P⊆AP ∧ R∩F⊆AF := by
  classical
  intro P F
  let _ : T2Space (ActualS1OriginalLabel H) := H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨D,cover⟩ := H.actualS1_true_old_sign_bands_partition_the_complement_of_the_same_labelled_old_cut a S0
  have Po : IsOpen P := H.actualS1_actual_labelled_old_side_band_is_open a S0.past S0.past_open
  have Fo : IsOpen F := H.actualS1_actual_labelled_old_side_band_is_open a S0.future S0.future_open
  have cov : R⊆P∪F := cover.symm ▸ miss
  have eqP : R∩P=R∩Fᶜ := by
    ext x
    refine ⟨fun X=>⟨X.1,fun Y=>Set.disjoint_left.mp D X.2 Y⟩,?_⟩
    exact fun X=>⟨X.1,(cov X.1).resolve_right X.2⟩
  have eqF : R∩F=R∩Pᶜ := by
    ext x
    refine ⟨fun X=>⟨X.1,fun Y=>Set.disjoint_left.mp D Y X.2⟩,?_⟩
    exact fun X=>⟨X.1,(cov X.1).resolve_left X.2⟩
  have pc : IsCompact (R∩P) := eqP.symm ▸ Rc.inter_right Fo.isClosed_compl
  have fc : IsCompact (R∩F) := eqF.symm ▸ Rc.inter_right Po.isClosed_compl
  have buffer (L O : Set (ActualS1OriginalLabel H)) (Lc : IsCompact L) (Oo : IsOpen O) (LO : L⊆O) :
      ∃ B : Set (ActualS1OriginalLabel H),IsCompact B ∧ IsClosed B ∧ L⊆interior B ∧ B⊆O := by
    choose Q Qc Qcl Qx QO using fun x : L=>
      H.actualS1_original_proper_projection_supplies_closed_buffer_in_any_true_label_window x.val O Oo (LO x.property)
    obtain ⟨N,cover⟩ := Lc.elim_finite_subcover (fun p=>interior (Q p)) (fun _=>isOpen_interior)
      (fun p P=>mem_iUnion.mpr ⟨⟨p,P⟩,Qx ⟨p,P⟩⟩)
    let B := ⋃ p : {p : L // p∈N},Q p.val
    have K : IsCompact B := isCompact_iUnion (fun p : {p : L // p∈N}=>Qc p.val)
    refine ⟨B,K,K.isClosed,?_,?_⟩
    · intro y Y
      obtain ⟨x,X⟩ := mem_iUnion.mp (cover Y)
      obtain ⟨j,J⟩ := mem_iUnion.mp X
      exact interior_mono ((subset_iUnion (fun p : {p : L // p∈N}=>Q p.val) ⟨x,j⟩) :
        Q x⊆B) J
    · rintro x X
      obtain ⟨p,Y⟩ := mem_iUnion.mp X
      exact QO p.val Y
  obtain ⟨Bp,Bpc,Bpcl,Rp,Op⟩ := buffer (R∩P) P pc Po inter_subset_right
  obtain ⟨Bf,Bfc,Bfcl,Rf,Of⟩ := buffer (R∩F) F fc Fo inter_subset_right
  refine ⟨interior Bp,interior Bf,C∩Bp,C∩Bf,isOpen_interior,isOpen_interior,
    Cc.inter_right Bpcl,Cc.inter_right Bfcl,?_,Rp,Rf,?_,?_,?_,?_,?_,?_⟩
  · exact D.mono (inter_subset_right.trans Op) (inter_subset_right.trans Of)
  · intro x X
    exact ⟨X.1,interior_subset X.2⟩
  · intro x X
    exact ⟨X.1,interior_subset X.2⟩
  · exact inter_subset_inter Subset.rfl Op
  · exact inter_subset_inter Subset.rfl Of
  · exact fun x X=>⟨RC X.1,interior_subset (Rp X)⟩
  · exact fun x X=>⟨RC X.1,interior_subset (Rf X)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_artificial_rim_has_two_compact_distinct_original_sign_bands
