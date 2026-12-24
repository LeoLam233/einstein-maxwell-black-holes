import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_HOLDER_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_CENTER_SHIFT_SHELL_R2

/-! Exact finite pre-principal-value set splitting. Both sources
remain the same before the three near/far/shift prices are applied. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_integral_two_domains_split
    (f g : SpaceModel→ℝ) (S T : Set SpaceModel)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hf : IntegrableOn f S) (hg : IntegrableOn g T) :
    (∫ x in S,f x)-(∫ x in T,g x)=
      (∫ x in S∩T,(f x-g x))+(∫ x in S\T,f x)-(∫ x in T\S,g x) := by
  have mS : MeasurableSet (S\T) := hS.diff hT
  have mT : MeasurableSet (T\S) := hT.diff hS
  have diS : Disjoint (S∩T) (S\T) := Set.disjoint_left.mpr (fun _ hx hy=>hy.2 hx.2)
  have diT : Disjoint (S∩T) (T\S) := Set.disjoint_left.mpr (fun _ hx hy=>hy.2 hx.1)
  have sS : (S∩T) ∪ (S\T)=S := by
    ext x
    constructor
    · rintro (h|h)
      · exact h.1
      · exact h.1
    · intro hx
      by_cases h : x∈T
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have sT : (S∩T) ∪ (T\S)=T := by
    ext x
    constructor
    · rintro (h|h)
      · exact h.2
      · exact h.1
    · intro hx
      by_cases h : x∈S
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr ⟨hx,h⟩
  have fI := hf.mono_set (inter_subset_left : S∩T⊆S)
  have gI := hg.mono_set (inter_subset_right : S∩T⊆T)
  have h₁ := setIntegral_union diS mS fI (hf.mono_set sdiff_subset)
  have h₂ := setIntegral_union diT mT gI (hg.mono_set sdiff_subset)
  rw [sS] at h₁
  rw [sT] at h₂
  rw [h₁,h₂,integral_sub fI gI]
  ring

theorem actualNewton_integral_two_domains_bound
    (f g : SpaceModel→ℝ) (S T : Set SpaceModel)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hf : IntegrableOn f S) (hg : IntegrableOn g T) :
    |(∫ x in S,f x)-(∫ x in T,g x)|≤
      (∫ x in S∩T,|f x-g x|)+(∫ x in S\T,|f x|)+(∫ x in T\S,|g x|) := by
  rw [actualNewton_integral_two_domains_split f g S T hS hT hf hg]
  have hAbs {A : Set SpaceModel} (F : SpaceModel→ℝ) :
      |∫ x in A,F x|≤∫ x in A,|F x| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ:=(volume : Measure SpaceModel).restrict A) F
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hAbs _) (hAbs _))) (hAbs _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_integral_two_domains_split
#print axioms EMClassification.Tod4.actualNewton_integral_two_domains_bound