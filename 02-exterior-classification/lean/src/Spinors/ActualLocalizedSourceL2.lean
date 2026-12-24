import integration_tod3.SpinActualWeakDivergenceLocalization
import Mathlib.MeasureTheory.Function.L2Space

/-! Each original H⁻¹ source slot of the chart localization is
genuinely L², by smooth compact multiplication of the same
locally L² data. No derivatives of the annihilator and no
unrelated measure enter this estimate. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff ENNReal BigOperators
noncomputable section

theorem true_compact_test_mul_L2 {μ : Measure CubePoint} {Ω : Opens CubePoint}
    {p u : CubePoint→ℝ} (hp : SmoothLocalTest Ω p)
    (hu : MemLp u 2 (μ.restrict Ω)) :
    MemLp (fun x=>p x*u x) 2 μ := by
  obtain ⟨c,hc⟩ := (hp.2.1.isCompact.image hp.1.continuous.abs).bddAbove
  let C := max c 0
  have C₀ : 0≤C := le_max_right _ _
  have B (x : CubePoint) : |p x|≤C := by
    by_cases h : x∈tsupport p
    · exact (hc ⟨x,h,rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport h,abs_zero]
      exact C₀
  have U := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have M : AEStronglyMeasurable (fun x=>p x*u x) (μ.restrict Ω) :=
    hp.1.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have V : Integrable (fun x=>(p x*u x)^2) (μ.restrict Ω) := by
    have M2 : AEStronglyMeasurable (fun x=>(p x*u x)^2) (μ.restrict Ω) := by
      have eq : (fun x=>(p x*u x)^2)=(fun x=>p x*u x)*(fun x=>p x*u x) := by
        funext x
        exact pow_two _
      rw [eq]
      exact M.mul M
    refine (U.const_mul (C^2)).mono' M2 ?_
    apply ae_of_all
    intro x
    change ‖(p x*u x)^2‖≤C^2*u x^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (p x*u x)),mul_pow]
    have s := pow_le_pow_left₀ (abs_nonneg (p x)) (B x) 2
    rw [sq_abs] at s
    exact mul_le_mul_of_nonneg_right s (sq_nonneg _)
  have I := (memLp_two_iff_integrable_sq M).mpr V
  have eq : (Ω : Set CubePoint).indicator (fun x=>p x*u x)=(fun x=>p x*u x) := by
    funext x
    by_cases hx : x∈Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hp.2.2 h)),zero_mul]
  have R := (memLp_indicator_iff_restrict (p:=2) (μ:=μ) Ω.isOpen.measurableSet).mpr I
  rwa [eq] at R

theorem true_L2_finset_sum {ι : Type*} (S : Finset ι) {μ : Measure CubePoint}
    (F : ι→CubePoint→ℝ) (h : ∀ i∈S,MemLp (F i) 2 μ) :
    MemLp (fun x=>∑ i∈S,F i x) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
  | @insert i S hi IH =>
      have E : (fun x=>∑ j∈insert i S,F j x)=F i+(fun x=>∑ j∈S,F j x) := by
        funext x
        change (∑ j∈insert i S,F j x)=F i x+∑ j∈S,F j x
        rw [Finset.sum_insert hi]
      rw [E]
      exact (h i (Finset.mem_insert_self i S)).add (IH (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem actual_localized_source_slots_L2
    {μ : Measure CubePoint} {Ω : Opens CubePoint}
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (u f χ : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (hU : MemLp u 2 (μ.restrict Ω)) (hF : MemLp f 2 (μ.restrict Ω))
    (hG : ∀ i,MemLp (F i) 2 (μ.restrict Ω)) (hχ : SmoothLocalTest Ω χ) :
    MemLp (fun x=>χ x*u x) 2 μ ∧
    MemLp (localizedScalarLoad A u f χ F) 2 μ ∧
    ∀ i,MemLp (localizedDivergenceLoad A u χ F i) 2 μ := by
  have h₀ := true_compact_test_mul_L2 hχ hF
  have h₁ := true_L2_finset_sum Finset.univ (fun i x=>chartDirectional (cubeCoordinate i) χ x*F i x)
    (fun i _=>true_compact_test_mul_L2 (hχ.directional (cubeCoordinate i)) (hG i))
  have h₂ := true_compact_test_mul_L2 (chart_divergence_test A hA hχ) hU
  refine ⟨true_compact_test_mul_L2 hχ hU,(h₀.add h₁).sub h₂,fun i=>?_⟩
  exact (true_compact_test_mul_L2 hχ (hG i)).sub
    (true_compact_test_mul_L2 (chart_cutoffFluxWeight_test A hA hχ i) hU)

#print axioms true_compact_test_mul_L2
#print axioms actual_localized_source_slots_L2
end
end EMClassification.Tod3.SpinWeak
