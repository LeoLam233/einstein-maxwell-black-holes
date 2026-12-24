import TOD4_TOD5_S1_ACTUAL_THE_SELECTED_ORIGINAL_FAR_CUT_COMPONENT_CONTAINS_EVERY_NATIVE_CLOSED_RADIAL_ANNULUS_BEFORE_TRUNCATION
import TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3

namespace EMClassification
open Set Filter Function Topology Tod4
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 17000000 in
/-- The same genuine outer end escapes an arbitrary compact
physical smoothing band. The proof uses its existing closed
cofinal marked tails and injectivity of its real coordinates.
The unchanged end is the original cut component, whose actual
remainder is represented inside its compact separated old
truncation. No properness of an invented retraction is needed. -/
theorem ClassificationInput.actualS1_its_one_compact_physical_smoothing_band_leaves_a_true_far_old_tail_with_compact_original_remainder
    (H : ClassificationInput (M:=M) (S:=S)) (core : H.OriginalMarkedCofinalCore)
    (x₀ : H.FarLabel) (L : Set M) (LC : IsCompact L) (rmin : ℝ) :
    let x := H.actualTailCut x₀
    ∃ r>max rmin H.R,
      ∃ (Tail : Set H.outside) (t₀ : H.outside) (K : Set M),
        t₀∈Tail∧IsPreconnected Tail∧IsCompact K∧
        Tail=(Subtype.val : H.outside→M) ⁻¹' endTail H.selectedEnd.ι r∧
        Tail⊆H.cutComponent x.val∧
        (∀ z∈Tail,z.val∉L)∧
        ∀ z∈H.cutComponent x.val\Tail,z.val∈K := by
  classical
  intro x
  obtain ⟨r₀,r₀H,closed⟩ := H.other_end_actual_selected_closed_tail_is_closed_in_ambient
  obtain ⟨r₁,r₁H,cut⟩ := H.actualS1_true_far_truncations_retain_the_same_labelled_old_cut_closure_off_the_closed_tail core x
  let a := max r₀ (max r₁ (max rmin H.R))+1
  have a₀ : r₀≤a := (le_max_left _ _).trans (by dsimp only [a]; linarith)
  have a₁ : r₁≤a := (le_max_left _ _).trans ((le_max_right _ _).trans (by dsimp only [a]; linarith))
  have ah : max rmin H.R<a := by
    have B : max rmin H.R≤max r₀ (max r₁ (max rmin H.R)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [a]
    linarith only [B]
  let v (i : ℕ) : ℝ := a+i
  have av (i : ℕ) : a≤v i := le_add_of_nonneg_right (Nat.cast_nonneg i)
  let U (i : ℕ) : Set M := (H.selectedEnd.ι '' {u : SpaceModel|v i≤‖u‖})ᶜ
  have Uo (i : ℕ) : IsOpen (U i) := (closed (v i) (a₀.trans (av i))).isOpen_compl
  have Hmin : H.selectedEnd.R₀<a := H.beyond_original_radius.trans ((le_max_right _ _).trans_lt ah)
  have cover : L⊆⋃ i : ℕ,U i := by
    intro q _
    by_cases Z : q∈U 0
    · exact mem_iUnion.mpr ⟨0,Z⟩
    · obtain ⟨u,Uu,qu⟩ : q∈H.selectedEnd.ι '' {u : SpaceModel|v 0≤‖u‖} := by
        simpa only [U,mem_compl_iff,not_not] using Z
      obtain ⟨i,I⟩ := exists_nat_gt (‖u‖-a)
      have iR : ‖u‖<v i := by dsimp only [v]; linarith only [I]
      have Y : q∈U i := by
        rintro ⟨w,Ww,qw⟩
        have u₀ : H.selectedEnd.R₀<‖u‖ := Hmin.trans_le ((av 0).trans Uu)
        have w₀ : H.selectedEnd.R₀<‖w‖ := Hmin.trans_le ((av i).trans Ww)
        have eq : w=u := congrArg Subtype.val (H.selectedEnd.embedded.injective (qw.trans qu.symm) :
          (⟨w,w₀⟩ : {k : SpaceModel//H.selectedEnd.R₀<‖k‖})=⟨u,u₀⟩)
        exact iR.not_ge (eq ▸ Ww)
      exact mem_iUnion.mpr ⟨i,Y⟩
  obtain ⟨J,finite⟩ := LC.elim_finite_subcover U Uo cover
  let N := J.sup id
  let r := v N
  have ar : a≤r := av N
  have rA : max rmin H.R<r := ah.trans_le ar
  have rH : H.R<r := (le_max_right _ _).trans_lt rA
  have avoid (q : M) (Q : q∈L) : q∈U N := by
    obtain ⟨i,I⟩ := mem_iUnion.mp (finite Q)
    obtain ⟨iJ,I'⟩ := mem_iUnion.mp I
    have iN : i≤N := Finset.le_sup (f:=id) iJ
    have castN : (i : ℝ)≤(N : ℝ) := by exact_mod_cast iN
    have qn : v i≤v N := by
      change a+(i : ℝ)≤a+(N : ℝ)
      linarith only [castN]
    rintro ⟨w,W,eq⟩
    exact I' ⟨w,qn.trans W,eq⟩
  let A := {u : SpaceModel|r<‖u‖}
  let s (u : A) : H.outside := (H.actualTailCut ⟨u.val,rH.trans u.property⟩).val
  have sE (u : A) : (s u).val=H.selectedEnd.ι u.val := H.actualTailCut_val _
  have sC : Continuous s := by
    apply continuous_induced_rng.mpr
    have same : (Subtype.val : H.outside→M)∘s=fun u : A=>H.selectedEnd.ι u.val := funext sE
    rw [same]
    exact H.selectedEnd.smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun u=>H.beyond_original_radius.trans (rH.trans u.property))
  have path : IsPathConnected A :=
    actualFarSpatialTail_pathConnected r ((H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le.trans rH.le)
  let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp path.isConnected.isPreconnected
  obtain ⟨u₀,U₀⟩ := path.isConnected.nonempty
  let u : A := ⟨u₀,U₀⟩
  let T := range s
  have TE : T=(Subtype.val : H.outside→M) ⁻¹' endTail H.selectedEnd.ι r := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val,w.property,(sE w).symm⟩
    · rintro ⟨w,W,e⟩
      let u : A := ⟨w,W⟩
      exact ⟨u,Subtype.ext ((sE u).trans e)⟩
  obtain ⟨labels,_,proj,lab,_⟩ :=
    H.actualS1_the_exact_selected_far_old_component_and_native_truncation_keep_all_its_own_radial_annuli x₀
  have TO : T⊆H.cutComponent x.val := by
    rintro _ ⟨w,rfl⟩
    let q : H.FarLabel := ⟨w.val,rH.trans w.property⟩
    obtain ⟨z,Z,zp⟩ := lab q
    have zP : z.val=(labels q).point := by first | exact zp | exact zp.symm
    have eq : z=s w := Subtype.ext (zP.trans ((proj q).trans (sE w).symm))
    exact eq ▸ Z
  let C := H.actualS1SelectedTruncatedOldClosure x r
  have CC : IsCompact C := (cut r (a₁.trans ar)).1
  let K : Set M := (OriginalExteriorSideGerm.point : ActualS1OriginalLabel H→M) '' C
  have Kc : IsCompact K := CC.image OriginalExteriorSideGerm.point_continuous
  refine ⟨r,rA,T,s u,K,mem_range_self _,isPreconnected_range sC,Kc,TE,TO,?_,?_⟩
  · intro z Z P
    have endfar := TE ▸ Z
    obtain ⟨w,W,eq⟩ : z.val∈endTail H.selectedEnd.ι r := endfar
    exact (avoid z.val P) ⟨w,(show r<‖w‖ from W).le,eq⟩
  · intro z Z
    let nativePair (p : M) (P : p∈H.outside) : OriginalLocalExteriorBranchPair H.outside p :=
      Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure P))
    let l := originalActualExteriorCanonicalInterior H.outside nativePair z
    have label : l∈H.otherEndActualSeparatedOriginalCut x.val := ⟨z,Z.1,rfl⟩
    have hEnd : l.point∉endTail H.selectedEnd.ι r := fun W=>Z.2 (TE.symm ▸ W)
    have retain : l∈C := subset_closure ⟨label,hEnd⟩
    exact ⟨l,retain,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_its_one_compact_physical_smoothing_band_leaves_a_true_far_old_tail_with_compact_original_remainder
