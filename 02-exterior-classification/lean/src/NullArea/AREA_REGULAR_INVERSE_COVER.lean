import NULL_AREA_REGULAR_COVER_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Return the inverse branches themselves, not just the disjoint
sets. At every admitted regular image point the corresponding written
height is C², including when the parameter set is only Borel. -/
theorem nullArea_regular_inverse_cover {F : E → E} {q : E → ℝ} {D : Set E}
    (hD : MeasurableSet D) (hne : D.Nonempty) (hinj : InjOn F D)
    (hReg : ∀ x ∈ D, ContDiffAt ℝ (1+1) F x ∧ ContDiffAt ℝ (1+1) q x ∧
      (fderiv ℝ F x).det ≠ 0) :
    ∃ e : ℕ → OpenPartialHomeomorph E E, ∃ B : ℕ → Set E,
      (∀ n, (e n : E → E) = F) ∧
      (∀ n, MeasurableSet (B n) ∧ B n ⊆ D ∧ B n ⊆ (e n).source ∧
        MeasurableSet (F '' B n) ∧
        ∀ y ∈ F '' B n, ContDiffAt ℝ (1+1) (q ∘ (e n).symm) y) ∧
      Pairwise (Disjoint on B) ∧ Pairwise (Disjoint on fun n => F '' B n) ∧
      (⋃ n, B n) = D := by
  classical
  let _ : Nonempty D := hne.to_subtype
  have hBranch (x : D) : ∃ e : OpenPartialHomeomorph E E,
      x.val ∈ e.source ∧ (e : E → E) = F := by
    obtain ⟨e,he,_,heF,_⟩ := rayFlux_regular_branch_of_det
      (hReg x x.property).1 (hReg x x.property).2.1 (hReg x x.property).2.2
    exact ⟨e,he,heF⟩
  choose e he heF using hBranch
  have hCov : D ⊆ ⋃ x : D, (e x).source := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,he ⟨x,hx⟩⟩
  have hL : IsLindelof D := isLindelof_iff_isLindelof_univ.mpr isLindelof_univ
  obtain ⟨k,hk⟩ := hL.indexed_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source) hCov
  let U := fun n => (e (k n)).source
  have hU (n : ℕ) : IsOpen (U n) := (e (k n)).open_source
  obtain ⟨B,hBm,hBsub,hBsep,hBCov⟩ :=
    rayFlux_disjoint_borel_pieces D U hD (fun n => (hU n).measurableSet) hk
  have hBD (n : ℕ) : B n ⊆ D := hBCov ▸ subset_iUnion B n
  refine ⟨e ∘ k,B,fun n => heF (k n),?_,hBsep,nullArea_regular_images_disjoint hBsep hBD hinj,hBCov⟩
  intro n
  refine ⟨hBm n,hBD n,hBsub n,?_,?_⟩
  · rw [← heF (k n)]
    exact nullArea_regular_image_borel (e (k n)) (hBm n) (hBsub n)
  · rintro y ⟨x,hx,rfl⟩
    let e' := e (k n)
    have hx' : x ∈ e'.source := hBsub n hx
    have he' : (e' : E → E) = F := heF (k n)
    have hy : F x ∈ e'.target := by rw [← he']; exact e'.map_source hx'
    have hxi : e'.symm (F x) = x := by rw [← he']; exact e'.left_inv hx'
    obtain ⟨T,hT⟩ := rayFlux_det_exists_equiv (fderiv ℝ F x) (hReg x (hBD n hx)).2.2
    have hInv : ContDiffAt ℝ (1+1) e'.symm (F x) := by
      apply e'.contDiffAt_symm hy
      · rw [hxi,he',hT]
        exact ((hReg x (hBD n hx)).1.differentiableAt (by decide)).hasFDerivAt
      · rw [hxi,he']
        exact (hReg x (hBD n hx)).1
    exact (hxi.symm ▸ (hReg x (hBD n hx)).2.1).comp _ hInv

end
end EMClassification
#print axioms EMClassification.nullArea_regular_inverse_cover
