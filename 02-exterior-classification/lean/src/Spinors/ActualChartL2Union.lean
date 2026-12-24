import integration_tod3.SpinActualFiniteChartCompactness
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! True strong L² on every full chart gives strong L² on their
whole finite union. Overlap multiplicity helps the upper bound; no
boundary-strip compactness or disjointness of charts is assumed. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem actual_finite_full_chart_L2_union {X I : Type*} [MeasurableSpace X]
    [Fintype I] {μ : Measure X} (W : I→Set X) (m : ∀ i,MeasurableSet (W i))
    (covers : ∀ x,∃ i,x∈W i) (e : ℕ→X→ℝ)
    (em : ∀ n,AEStronglyMeasurable (e n) μ) (e0 : ∀ n x,0≤e n x)
    (iL : ∀ n i,IntegrableOn (e n) (W i) μ)
    (cL : ∀ i,Tendsto (fun n=>∫ x in W i,e n x ∂μ) atTop (𝓝 0)) :
    (∀ n,Integrable (e n) μ) ∧ Tendsto (fun n=>∫ x,e n x ∂μ) atTop (𝓝 0) := by
  classical
  let F : ℕ→Finset I→X→ℝ := fun n S x=>∑ i∈S,(W i).indicator (e n) x
  have FI (n : ℕ) (S : Finset I) : Integrable (F n S) μ := by
    induction S using Finset.induction_on with
    | empty =>
      simp [F]
    | @insert j S hS IH =>
      have fadd : F n (insert j S)=(W j).indicator (e n)+F n S := by
        funext x
        simp only [F,Finset.sum_insert hS,Pi.add_apply]
      rw [fadd]
      exact ((integrable_indicator_iff (m j)).2 (iL n j)).add IH
  have FX (n : ℕ) (S : Finset I) :
      (∫ x,F n S x ∂μ)=∑ i∈S,(∫ x in W i,e n x ∂μ) := by
    induction S using Finset.induction_on with
    | empty => simp [F]
    | @insert j S hS IH =>
      have fadd : F n (insert j S)=(W j).indicator (e n)+F n S := by
        funext x
        simp only [F,Finset.sum_insert hS,Pi.add_apply]
      rw [fadd]
      change (∫ x,(W j).indicator (e n) x+F n S x ∂μ)=_
      rw [integral_add ((integrable_indicator_iff (m j)).2 (iL n j)) (FI n S),
        integral_indicator (m j),IH,Finset.sum_insert hS]
  have B (n : ℕ) (x : X) : e n x≤F n Finset.univ x := by
    obtain ⟨i,hi⟩ := covers x
    have Q := Finset.single_le_sum (s:=Finset.univ) (a:=i)
      (f:=fun j=>(W j).indicator (e n) x)
      (fun j _=>indicator_nonneg (fun y _=>e0 n y) _) (Finset.mem_univ i)
    rw [indicator_of_mem hi] at Q
    exact Q
  have EI (n : ℕ) : Integrable (e n) μ :=
    (FI n Finset.univ).mono' (em n)
      (Eventually.of_forall fun x=>by simpa [Real.norm_of_nonneg (e0 n x)] using B n x)
  have EP (n : ℕ) : (∫ x,e n x ∂μ)≤∑ i : I,(∫ x in W i,e n x ∂μ) := by
    rw [←FX]
    exact integral_mono (EI n) (FI n Finset.univ) (B n)
  have S (A : Finset I) :
      Tendsto (fun n=>∑ i∈A,(∫ x in W i,e n x ∂μ)) atTop (𝓝 0) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j A hA IH => simpa only [Finset.sum_insert hA,zero_add] using (cL j).add IH
  refine ⟨EI,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (S Finset.univ)
    (Eventually.of_forall fun n=>integral_nonneg (e0 n)) (Eventually.of_forall EP)

#print axioms actual_finite_full_chart_L2_union
end
end EMClassification.Tod3.SpinCompactness
