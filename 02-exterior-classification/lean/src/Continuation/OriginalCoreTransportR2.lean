import C30RLead14ClosedPathAssemblyR3
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_COMPACT_CORE_HAS_ONE_TRUE_FIXED_END_TIMELIKE_PATH_DIAMOND_FOR_ALL_LATER_GRAPH_METRICS_R3

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S] [TopologicalSpace B] [ChartedSpace SpaceModel B]

section

omit [IsManifold STModel ∞ M] in
/-- Re-read the two coordinates and their true velocities along the same
old curves. This transports actual core paths when their whole compact
diamond lies in the unchanged part of the filling. -/
theorem c30rLead14_original_diamond_pieces_read_as_actual_filled_pieces_in_a_retained_copy
    (g : MetricField M) (V : (x : M)→TVec x) (L : Set M)
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (t : M→ℝ) (X : M→B) (tc : ContinuousOn t L) (xc : ContinuousOn X L)
    (td : ∀ x∈L,MDifferentiableAt STModel RModel t x)
    (xd : ∀ x∈L,MDifferentiableAt STModel CutModel X x)
    (read : ∀ x∈L,∀ v : TVec x,FutureTimelike g V x v→
      let z := (actualStationaryRealTangent (mfderiv STModel RModel t x v),mfderiv STModel CutModel X x v)
      0<z.1∧filledADMShiftPair (A (X x)) (h (X x)) (Z (X x)) 1 z z<0)
    {p q : M} (P : actualGraphTrueTimelikeConnectsOn g V L p q) :
    Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (t p,X p) (t q,X q) := by
  have edge {p q : M} (P : actualGraphTrueTimelikePieceOn g V L p q) :
      actualFillingOriginalSplitPiece A h Z 1 (t p,X p) (t q,X q) := by
    obtain ⟨c,ca,cb,cm,cc,cv⟩ := P
    refine ⟨t∘c,X∘c,by simp [ca],by simp [cb],tc.comp cc cm,xc.comp cc cm,?_⟩
    intro s S
    have Ls : c s∈L := cm (Ioo_subset_Icc_self S)
    obtain ⟨cd,C⟩ := cv s S
    have T := (td (c s) Ls).comp s cd
    have J := (xd (c s) Ls).comp s cd
    have T' : DifferentiableAt ℝ (t∘c) s :=
      mdifferentiableAt_iff_differentiableAt.mp T
    have times := congrArg (fun y : TangentSpace RModel s→L[ℝ] TangentSpace RModel (t (c s))=>
      actualStationaryRealTangent (y (show ℝ from 1))) (mfderiv_comp s (td (c s) Ls) cd)
    rw [mfderiv_eq_fderiv] at times
    have readT : deriv (t∘c) s=actualStationaryRealTangent (mfderiv STModel RModel t (c s) (velocity c s)) :=
      T'.hasFDerivAt.hasDerivAt.deriv.symm.trans times
    have readX : mfderiv RModel CutModel (X∘c) s (show ℝ from 1)=
        mfderiv STModel CutModel X (c s) (velocity c s) := by
      rw [mfderiv_comp s (xd (c s) Ls) cd]
      rfl
    refine ⟨T',J,?_⟩
    dsimp only
    rw [readT,readX]
    exact read (c s) Ls (velocity c s) C
  induction P with
  | single H => exact Relation.TransGen.single (edge H)
  | tail _ H ih => exact ih.tail (edge H)

set_option maxHeartbeats 0 in
/-- The compact carrier of the old causal diamonds is chosen from the
old input first. Any later filled copy retaining that carrier, with its
actual physical readout and the normalized original clock, inherits the
native core path book rather than taking such a book as a premise. -/
theorem c30rLead14_original_input_chooses_the_retained_copy_core_path_tube
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (hz : H.R<‖z‖)
    (K : Set H.outside) (KC : IsCompact K) :
    ∃ (a b : ℝ) (L : Set M),IsCompact L∧L⊆H.outside ∧
      ∀ (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
        (t : M→ℝ) (X : M→B) (x₀ : B),
      ContinuousOn t L → ContinuousOn X L →
      (∀ x∈L,MDifferentiableAt STModel RModel t x) →
      (∀ x∈L,MDifferentiableAt STModel CutModel X x) →
      (∀ x∈L,∀ v : TVec x,FutureTimelike H.g H.timeDirection x v→
        let z := (actualStationaryRealTangent (mfderiv STModel RModel t x v),mfderiv STModel CutModel X x v)
        0<z.1∧filledADMShiftPair (A (X x)) (h (X x)) (Z (X x)) 1 z z<0) →
      (∀ q∈K,t q.val=0) →
      X (H.flow.eval a (H.selectedEnd.ι z))=x₀ →
      X (H.flow.eval b (H.selectedEnd.ι z))=x₀ →
      filledADMShiftPair (A x₀) (h x₀) (Z x₀) 1 (1,0) (1,0)<0 →
      ∃ C≥0,C30RLead14ActualFilledCorePaths A h Z x₀ ((fun q : H.outside=>X q.val) '' K) C := by
  obtain ⟨a,b,L,LC,LD,P⟩ :=
    H.actualGraph_the_original_compact_core_and_one_true_outer_line_pay_a_fixed_compact_timelike_path_window z hz K KC
  refine ⟨a,b,L,LC,LD,?_⟩
  intro A h Z t X x₀ tc xc td xd read t₀ xA xB T
  let f := fun r=>H.flow.eval r (H.selectedEnd.ι z)
  let C := |t (f a)|+|t (f b)|
  have C0 : 0≤C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have F : -C≤t (f a) := by
    have a := neg_abs_le (t (f a))
    dsimp only [C]
    linarith only [a,abs_nonneg (t (f b))]
  have G : t (f b)≤C := by
    have b := le_abs_self (t (f b))
    dsimp only [C]
    linarith only [b,abs_nonneg (t (f a))]
  refine ⟨C,C0,?_⟩
  rintro _ ⟨q,Q,rfl⟩
  have J := c30rLead14_original_diamond_pieces_read_as_actual_filled_pieces_in_a_retained_copy
    H.g H.timeDirection L A h Z t X tc xc td xd read (P q Q).1
  have R := c30rLead14_original_diamond_pieces_read_as_actual_filled_pieces_in_a_retained_copy
    H.g H.timeDirection L A h Z t X tc xc td xd read (P q Q).2
  rw [t₀ q Q,xA] at J
  rw [t₀ q Q,xB] at R
  change Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (t (f a),x₀) (0,X q.val) at J
  change Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,X q.val) (t (f b),x₀) at R
  constructor
  · rcases F.eq_or_lt with E | E
    · simpa only [←E] using J
    · exact (Relation.TransGen.single
        (c30rLead14_actual_timelike_reference_orbit_supplies_waiting A h Z x₀ (-C) (t (f a)) E T)).trans J
  · rcases G.eq_or_lt with E | E
    · simpa only [E] using R
    · exact R.tail (c30rLead14_actual_timelike_reference_orbit_supplies_waiting A h Z x₀ (t (f b)) C E T)

end
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_original_input_chooses_the_retained_copy_core_path_tube
