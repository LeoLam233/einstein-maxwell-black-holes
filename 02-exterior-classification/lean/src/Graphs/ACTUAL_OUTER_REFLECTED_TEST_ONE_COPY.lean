import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A genuinely symmetric compact test on the reflected physical
filling descends to each copy. The actual join is a null set for
the physical measure and is not charged any boundary term. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actualOuter_same_reflected_compact_test_gives_one_copy_flux_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r : X→X) (R : MeasurePreserving r μ μ) (E : MeasurableEmbedding r)
    (A : Set X) (Am : MeasurableSet A)
    (J : AEDisjoint μ A (r⁻¹' A))
    (p : X→ℝ) (I : Integrable p μ)
    (symm : (p∘r)=ᵐ[μ]p)
    (off : ∀ᵐ x ∂μ,x∉A∪(r⁻¹' A)→p x=0)
    (zero : (∫ x,p x ∂μ)=0) :
    (∫ x in A,p x ∂μ)=0 := by
  let A' := r⁻¹' A
  have A'm : MeasurableSet A' := R.measurable Am
  have eq : (∫ x in A',p x ∂μ)=(∫ x in A,p x ∂μ) := by
    rw [←integral_congr_ae (ae_restrict_of_ae symm)]
    exact R.setIntegral_preimage_emb E p A
  have U : (∫ x in A∪A',p x ∂μ)=0 :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero off).trans zero
  rw [setIntegral_union₀ J A'm.nullMeasurableSet I.integrableOn I.integrableOn,eq] at U
  linarith only [U]

theorem actualOuter_same_reflected_compact_test_controls_annular_and_static_parts
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r : X→X) (R : MeasurePreserving r μ μ) (E : MeasurableEmbedding r)
    (U T : Set X) (Um : MeasurableSet U) (Tm : MeasurableSet T)
    (sep : Disjoint U T)
    (J : AEDisjoint μ (U∪T) (r⁻¹' (U∪T)))
    (p : X→ℝ) (I : Integrable p μ)
    (symm : (p∘r)=ᵐ[μ]p)
    (off : ∀ᵐ x ∂μ,x∉(U∪T)∪(r⁻¹' (U∪T))→p x=0)
    (zero : (∫ x,p x ∂μ)=0) :
    (∫ x in U,p x ∂μ)+(∫ x in T,p x ∂μ)=0 := by
  have A := actualOuter_same_reflected_compact_test_gives_one_copy_flux_zero
    μ r R E (U∪T) (Um.union Tm) J p I symm off zero
  rwa [setIntegral_union sep Tm I.integrableOn I.integrableOn] at A

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_reflected_compact_test_gives_one_copy_flux_zero
#print axioms EMClassification.Tod4.actualOuter_same_reflected_compact_test_controls_annular_and_static_parts