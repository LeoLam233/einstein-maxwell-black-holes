import TOD6_OTHER_END_ACTUAL_C30R_THE_ONE_SECTION_FROM_THE_ORIGINAL_MARKED_CUT_CARRIES_ALL_COORIENTED_SMOOTH_INTERIOR_GERMS_ITS_OWN_PROPER_PROJECTION_AND_ONE_TRUE_POSITIVE_REMOTE_BRANCH_WITH_ITS_ENTIRE_MIXED_FINITE_EDGE_R2
import DOC_ACTUAL_DISTINGUISHED_ORBIT_END_UNIQUE
import DOC_ACTUAL_DISTINGUISHED_ORBIT_END
import TOD6_HORIZON_ACTUAL_SEPARATED_CANONICAL_INTERIOR_HOMEOMORPH
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_ALL_CLOSURE_BRANCH_PAIR_R9

/-! Every nondistinguished orbit-space end has a nonempty trace on the *same*
finite separated edge. No collars, end-wise transverse curves, classification
of surfaces, or assumed end list are used. The conclusion alone is not yet
the bijection between edge components and ends. -/
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
namespace C30RSeatEnds
noncomputable section
private abbrev KC (Q : Type*) [TopologicalSpace Q] := {s : Set Q // IsCompact s}
private def joinK {Q : Type*} [TopologicalSpace Q] (K L : KC Q) : KC Q :=
  ⟨K.val ∪ L.val, K.property.union L.property⟩

private theorem compactAnchoredTrace {Q Z : Type*} [TopologicalSpace Q] [TopologicalSpace Z]
    (C : Set Z) (hC : IsCompact C) (B : KC Q) (A : KC Q → Set Z)
    (anti : ∀ K L : KC Q, K.val ⊆ L.val → A L ⊆ A K)
    (hits : ∀ K, (A K).Nonempty) (base : A B ⊆ C) :
    ∃ l ∈ C, ∀ K, l ∈ closure (A K) := by
  classical
  by_contra! bad
  have cov : C ⊆ ⋃ K, (closure (A K))ᶜ := by
    intro l hl
    obtain ⟨K,h⟩ := bad l hl
    exact mem_iUnion.mpr ⟨K,h⟩
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover _ (fun _ => isClosed_closure.isOpen_compl) cov
  have upper (t : Finset (KC Q)) :
      ∃ K : KC Q, B.val ⊆ K.val ∧ ∀ k ∈ t, k.val ⊆ K.val := by
    induction t using Finset.induction_on with
    | empty => exact ⟨B,Subset.rfl,by simp⟩
    | @insert k t _ ih =>
      obtain ⟨L,hB,hL⟩ := ih
      refine ⟨joinK k L,hB.trans subset_union_right,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact subset_union_left
      · exact (hL j hj).trans subset_union_right
  obtain ⟨L,bL,kL⟩ := upper s
  obtain ⟨l,hl⟩ := hits L
  obtain ⟨k,hk,avoid⟩ := mem_iUnion₂.mp (hs (base (anti B L bL hl)))
  exact avoid (subset_closure (anti k L (kL k hk) hl))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
open Tod4

/-- An inner end has at least one actual finite separated edge label that is
in the closure of the points of this very section over every one of its
compact-complement components. This specifies the end itself, not just some
unbounded sequence. -/
theorem end_has_physical_trace_on_the_same_edge
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (onto : Surjective (fun p:R.sectionSet => H.actualOrbitProjection p.val))
    (d e : TopologicalEnd (OrbitSpace H.flow H.outside))
    (isAF : IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι d) (ne : e ≠ d) :
    ∃ l : ActualS1OriginalLabel H,
      l ∈ closure (actualS1OriginalInteriorLabels H R.sectionSet) ∧ l.point ∉ H.outside ∧
      ∀ K, l ∈ closure (actualS1OriginalInteriorLabels H
        (R.sectionSet ∩ (H.actualOrbitProjection ⁻¹' e.side K))) := by
  classical
  let Q := OrbitSpace H.flow H.outside
  let π : H.outside → Q := H.actualOrbitProjection
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace (H:=SpaceModel) (M:=Q)
  have sep : ∃ K : KC Q, ¬(e.side K ∩ d.side K).Nonempty := by
    by_contra! h
    exact ne (actualTopologicalEnd_eq_of_commonSides e d h)
  obtain ⟨K₀,dis⟩ := sep
  obtain ⟨r,far⟩ := isAF K₀
  let A : Set SpaceModel := closedBall 0 (max r R.R) ∩ {x | R.R ≤ ‖x‖}
  have aC : IsCompact A := (isCompact_closedBall (0:SpaceModel) _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp aC
  let toFar : A → H.FarLabel := fun x => ⟨x.val,R.radius.trans_le x.property.2⟩
  have cf : Continuous toFar := continuous_subtype_val.subtype_mk _
  let ann : A → Q := H.actualTailQuotient ∘ toFar
  have annC : IsCompact (range ann) := isCompact_range (H.actualTailQuotient_openEmbedding.continuous.comp cf)
  let B : KC Q := ⟨K₀.val ∪ range ann,K₀.property.union annC⟩
  have avoid (p:H.outside) (hp:π p ∈ e.side B) :
      p ∉ ((Subtype.val:H.outside → M) ⁻¹' endTail H.selectedEnd.ι R.R) := by
    rintro ⟨x,hx,he⟩
    change R.R < ‖x‖ at hx
    let u : H.FarLabel := ⟨x,R.radius.trans hx⟩
    have eq : H.actualTailQuotient u = π p :=
      congrArg H.actualOrbitProjection (Subtype.ext ((H.actualTailCut_val u).trans he))
    by_cases h : r < ‖x‖
    · obtain ⟨hm,hd⟩ := far x h
      have pe : (⟨H.selectedEnd.ι x,hm⟩:H.outside) = p := Subtype.ext he
      have hd' : π p ∈ d.side K₀ := by
        change H.actualOrbitProjection (⟨H.selectedEnd.ι x,hm⟩:H.outside) ∈ d.side K₀ at hd
        rwa [pe] at hd
      exact dis ⟨π p,e.compatible K₀ B subset_union_left hp,hd'⟩
    · have ab : x ∈ A := ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact (le_of_not_gt h).trans (le_max_left _ _)),hx.le⟩
      obtain ⟨z,hz,hside⟩ := e.component B
      have escape : π p ∉ B.val := connectedComponentIn_subset _ _ (hside ▸ hp)
      exact escape (Or.inr ⟨⟨x,ab⟩,eq⟩)
  let X : KC Q → Set H.outside := fun k => R.sectionSet ∩ π ⁻¹' e.side k
  let F := fun k => actualS1OriginalInteriorLabels H (X k)
  let C := closure (actualS1OriginalInteriorLabels H (R.sectionSet \
    ((Subtype.val : H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R)))
  have anti (K L : KC Q) (inc : K.val ⊆ L.val) : F L ⊆ F K := by
    rintro l ⟨z,hz,eq⟩
    exact ⟨z,⟨hz.1,e.compatible K L inc hz.2⟩,eq⟩
  have hits (K : KC Q) : (F K).Nonempty := by
    obtain ⟨q,qK,read⟩ := e.component K
    obtain ⟨p,hp⟩ := onto q
    change H.actualOrbitProjection p.val=q at hp
    have inX : p.val ∈ X K := ⟨p.property, by
      change H.actualOrbitProjection p.val ∈ e.side K
      rw [hp,read];exact mem_connectedComponentIn qK⟩
    let b := fun (x:M) (hx:x∈H.outside) =>
      Classical.choice (H.original_exterior_actual_local_branch_pair_at_all_closure (subset_closure hx))
    exact ⟨originalActualExteriorCanonicalInterior H.outside b p.val,p.val,inX,rfl⟩
  have base : F B ⊆ C := by
    rintro l ⟨p,hp,eq⟩
    exact subset_closure ⟨p,⟨hp.1,avoid p hp.2⟩,eq⟩
  obtain ⟨l,lc,hit⟩ := compactAnchoredTrace C R.compactRemainder B F anti hits base
  have incl : F B ⊆ actualS1OriginalInteriorLabels H R.sectionSet := by
    rintro z ⟨v,hv,eq⟩;exact ⟨v,hv.1,eq⟩
  refine ⟨l,closure_mono incl (hit B),?_,hit⟩
  intro hi
  let p : H.outside := ⟨l.point,hi⟩
  obtain ⟨K,kC,kN⟩ := exists_compact_mem_nhds (π p)
  let k : KC Q := ⟨K,kC⟩
  have inside : π p ∈ interior K := mem_interior_iff_mem_nhds.mpr kN
  let U : Set H.outside := π ⁻¹' interior K
  have uO : IsOpen U := isOpen_interior.preimage H.actualOutsideOrbitOpenProjection.continuous
  have aO : IsOpen ((Subtype.val:H.outside → M) '' U) := H.actualOutside_isOpen.isOpenEmbedding_subtypeVal.isOpenMap U uO
  have inAmbient := H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure (X k) l (hit k)
  obtain ⟨_,⟨v,vU,hv⟩,⟨w,wX,hw⟩⟩ :=
    mem_closure_iff.mp inAmbient _ aO ⟨p,inside,rfl⟩
  have eq : v=w := Subtype.ext (hv.trans hw.symm)
  have hval : π w ∈ K := interior_subset (eq ▸ vU)
  obtain ⟨q,qk,hside⟩ := e.component k
  have impossible : π w ∈ k.valᶜ := connectedComponentIn_subset _ _ (hside ▸ wX.2)
  exact impossible hval

end
end C30RSeatEnds
end EMClassification
#print axioms EMClassification.C30RSeatEnds.end_has_physical_trace_on_the_same_edge
