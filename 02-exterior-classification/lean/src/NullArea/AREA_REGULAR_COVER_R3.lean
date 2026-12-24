import NULL_AREA_REGULAR_DET_BRANCH
import NULL_AREA_REGULAR_IMAGE_BOREL_R3
import NULL_AREA_DISJOINT_BOREL_R3
import Mathlib.Topology.Compactness.Lindelof

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Regular parameters of a fixed genuine smooth projected beam
are covered by countably many actual inverse charts. The submitted cut
set may be only Borel; the inverse charts are obtained on its ambient
open parameter domain. -/
theorem nullArea_regular_cover_countable {F : E → E} {q : E → ℝ}
    {R : Set E}
    (hReg : ∀ x ∈ R, ContDiffAt ℝ (1+1) F x ∧ ContDiffAt ℝ (1+1) q x ∧
      (fderiv ℝ F x).det ≠ 0)
    {D : Set E} (hD : MeasurableSet D) (hsub : D ⊆ R) (hinj : InjOn F D) :
    ∃ U : ℕ → Set E, ∃ B : ℕ → Set E,
      (∀ j, IsOpen (U j)) ∧ (∀ j, MeasurableSet (B j)) ∧
      (∀ j, B j ⊆ U j) ∧ Pairwise (Disjoint on B) ∧
      (⋃ j, B j) = D ∧ (∀ j, MeasurableSet (F '' B j)) ∧
      Pairwise (Disjoint on fun j => F '' B j) := by
  classical
  by_cases hNE : R.Nonempty
  · let _ : Nonempty R := hNE.to_subtype
    have hBranch (x : R) : ∃ e : OpenPartialHomeomorph E E,
        x.val ∈ e.source ∧ (e : E → E) = F := by
      obtain ⟨e,he,_,heF,_⟩ := rayFlux_regular_branch_of_det
        (hReg x x.property).1 (hReg x x.property).2.1 (hReg x x.property).2.2
      exact ⟨e,he,heF⟩
    choose e he heF using hBranch
    have hCov : R ⊆ ⋃ x : R, (e x).source := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,he ⟨x,hx⟩⟩
    have hL : IsLindelof R := isLindelof_iff_isLindelof_univ.mpr isLindelof_univ
    obtain ⟨k,hk⟩ :=
      hL.indexed_countable_subcover
        (fun x => (e x).source) (fun x => (e x).open_source) hCov
    let U := fun n => (e (k n)).source
    have hU (n : ℕ) : IsOpen (U n) := (e (k n)).open_source
    obtain ⟨B,hBm,hBsub,hBsep,hBCov⟩ :=
      rayFlux_disjoint_borel_pieces D U hD (fun n => (hU n).measurableSet) (hsub.trans hk)
    refine ⟨U,B,hU,hBm,hBsub,hBsep,hBCov,?_,?_⟩
    · intro j
      rw [← heF (k j)]
      exact nullArea_regular_image_borel (e (k j)) (hBm j) (hBsub j)
    · exact nullArea_regular_images_disjoint hBsep (fun j => hBCov ▸ subset_iUnion B j) hinj
  · have hR0 : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hNE
    have hD0 : D = ∅ := subset_eq_empty hsub hR0
    refine ⟨fun _ => ∅,fun _ => ∅,fun _ => isOpen_empty,fun _ => MeasurableSet.empty,
      fun _ => Subset.rfl,fun _ _ _ => by simp,?_,?_,?_⟩
    · simp [hD0]
    · simp
    · intro i j _
      simp

end
end EMClassification
#print axioms EMClassification.nullArea_regular_cover_countable
