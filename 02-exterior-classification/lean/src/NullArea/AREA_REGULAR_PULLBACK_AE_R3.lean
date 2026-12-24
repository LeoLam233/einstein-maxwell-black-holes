import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import NULL_AREA_REGULAR_PREIMAGE_NULL_R3
import NULL_AREA_REGULAR_IMAGE_BOREL_R3

open Set Filter Function MeasureTheory
namespace EMClassification

/-- Pull an a.e. graph comparison back to the affine parameters of a
regular inverse chart. Although its derivative determinant may not
have a uniform lower bound on the whole piece, nonvanishing suffices. -/
theorem nullArea_regular_pullback_ae {A : Set SpaceModel} {F : SpaceModel → SpaceModel}
    (hA : MeasurableSet A) (hI : MeasurableSet (F '' A)) (hin : InjOn F A)
    (hF : ∀ x ∈ A, DifferentiableAt ℝ F x)
    (hReg : ∀ x ∈ A, (fderiv ℝ F x).det ≠ 0)
    {P : SpaceModel → Prop} (hP : MeasurableSet {y | P y})
    (hp : ∀ᵐ y ∂volume.restrict (F '' A), P y) :
    ∀ᵐ x ∂volume.restrict A, P (F x) := by
  let N := F '' A ∩ {y | ¬P y}
  have hNm : MeasurableSet N := hI.inter hP.compl
  have hN : volume N = 0 := by
    have hh := (ae_restrict_iff' hI).1 hp
    rw [ae_iff] at hh
    convert hh using 2
    ext y
    simp only [N,mem_inter_iff,mem_ofPred_eq,not_imp]
  have hFcont : ContinuousOn F A := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hFme : Measurable (fun x : A => F x.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hFcont).measurable
  let B : Set A := (fun x : A => F x.val) ⁻¹' N
  have hB : MeasurableSet B := hNm.preimage hFme
  have hE : Subtype.val '' B = A ∩ F ⁻¹' N := by
    ext x
    constructor
    · rintro ⟨⟨x,hx⟩,hNx,rfl⟩
      exact ⟨hx,hNx⟩
    · rintro ⟨hx,hNx⟩
      exact ⟨⟨x,hx⟩,hNx,rfl⟩
  have hpre : MeasurableSet (A ∩ F ⁻¹' N) := by
    rw [← hE]
    exact (MeasurableEmbedding.subtype_coe hA).measurableSet_image' hB
  have hz := nullArea_regular_preimage_null volume
    (f':=fderiv ℝ F) (fun x hx => (hF x hx).hasFDerivAt.hasFDerivWithinAt)
    hin hReg hN hpre
  apply (ae_restrict_iff' hA).2
  rw [ae_iff]
  apply measure_mono_null _ hz
  intro x hx
  have h : x ∈ A ∧ ¬P (F x) := not_imp.mp hx
  exact ⟨h.1,⟨mem_image_of_mem F h.1,h.2⟩⟩

end EMClassification
#print axioms EMClassification.nullArea_regular_pullback_ae
