import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_TERMINAL_IMAGE_R2
import NULL_AREA_REGULAR_COVER_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification

/-- The terminal subset itself need not be Borel. A countable cover
by open smooth germs and a measurable null hull supply valid domains
for the area formula, still giving zero actual projected volume. -/
theorem nullArea_null_subset_projected {D : Set SpaceModel} {F : SpaceModel → SpaceModel}
    (hD : volume D = 0) (hF : ∀ x ∈ D, ContDiffAt ℝ (1+1) F x) :
    volume (F '' D) = 0 := by
  classical
  by_cases hne : D.Nonempty
  · let _ : Nonempty D := hne.to_subtype
    have hlocal (x : D) : ∃ U : Set SpaceModel,
        IsOpen U ∧ x.val ∈ U ∧ ∀ y ∈ U, DifferentiableAt ℝ F y := by
      have h := (hF x x.property).eventually (by decide)
      obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
      exact ⟨U,ho,hx,fun y hy => (show ContDiffAt ℝ (1+1) F y from hU hy).differentiableAt (by decide)⟩
    choose U ho hx hu using hlocal
    have hcover : D ⊆ ⋃ x : D, U x := fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
    have hl : IsLindelof D := isLindelof_iff_isLindelof_univ.mpr isLindelof_univ
    obtain ⟨seq,hseq⟩ := hl.indexed_countable_subcover U ho hcover
    let A := fun n : ℕ => U (seq n) ∩ toMeasurable volume D
    have ham (n : ℕ) : MeasurableSet (A n) :=
      (ho (seq n)).measurableSet.inter (measurableSet_toMeasurable volume D)
    have ha0 (n : ℕ) : volume (A n) = 0 := by
      apply measure_mono_null inter_subset_right
      rw [measure_toMeasurable,hD]
    have hnull (n : ℕ) : volume (F '' A n) = 0 :=
      rayFlux_null_parameter_image volume (f':=fderiv ℝ F) (ham n) (ha0 n)
        (fun x hx' => (hu (seq n) x hx'.1).hasFDerivAt.hasFDerivWithinAt)
    apply measure_mono_null _ (measure_iUnion_null hnull)
    rintro _ ⟨x,hx',rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hseq hx')
    exact mem_iUnion.mpr ⟨n,mem_image_of_mem F ⟨hn,subset_toMeasurable volume D hx'⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,image_empty,measure_empty]

end EMClassification
#print axioms EMClassification.nullArea_null_subset_projected
