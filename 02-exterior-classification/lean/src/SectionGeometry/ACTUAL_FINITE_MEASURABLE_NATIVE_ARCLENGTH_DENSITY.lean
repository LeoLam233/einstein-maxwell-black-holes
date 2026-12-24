import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Finitely many original chart readings of the same speed patch
measurably and retain both uniform bounds. On overlaps the actual speed
is unchanged a.e.; where no chart is active the extension is the given
lower constant. The local readings are not averaged to different speeds. -/
theorem actualS1_finite_measurable_native_speeds_patch_same_density
    {I : Type*} [Fintype I] (U : I→Set ℝ) (μ : I→ℝ→ℝ)
    (Um : ∀ i,MeasurableSet (U i)) (Mm : ∀ i,Measurable (μ i))
    (c C : ℝ) (cC : c≤C)
    (glue : ∀ᵐ t ∂(volume : Measure ℝ),∀ i j,t∈U i→t∈U j→μ i t=μ j t)
    (cap : ∀ᵐ t ∂(volume : Measure ℝ),∀ i,t∈U i→c≤μ i t ∧ μ i t≤C) :
    ∃ ρ : ℝ→ℝ,Measurable ρ ∧
      ∀ᵐ t ∂(volume : Measure ℝ),c≤ρ t ∧ ρ t≤C ∧ ∀ i,t∈U i→ρ t=μ i t := by
  classical
  let w := fun i=> (U i).indicator (fun _ : ℝ=>(1:ℝ))
  let n := fun t=>∑ i,w i t
  let k := fun t=>∑ i,(U i).indicator (μ i) t
  let ρ := fun t=>k t/n t+c*(1-n t/n t)
  have hn : Measurable n := Finset.measurable_sum _ (fun i _=>measurable_const.indicator (Um i))
  have hk : Measurable k := Finset.measurable_sum _ (fun i _=>(Mm i).indicator (Um i))
  refine ⟨ρ,(hk.div hn).add (measurable_const.mul (measurable_const.sub (hn.div hn))),?_⟩
  filter_upwards [glue,cap] with t G B
  have W (i : I) : 0≤w i t := by
    by_cases h : t∈U i <;> simp [w,h]
  have read (i : I) (I₀ : t∈U i) : ρ t=μ i t := by
    have n0 : 0<n t := by
      have q : w i t≤n t := Finset.single_le_sum (fun j _=>W j) (Finset.mem_univ i)
      have Z : w i t=1 := Set.indicator_of_mem I₀ _
      rw [Z] at q
      exact zero_lt_one.trans_le q
    have e : k t=μ i t*n t := by
      unfold k n
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : t∈U j
      · simp only [w,Set.indicator_of_mem h,mul_one]
        exact (G i j I₀ h).symm
      · simp only [w,Set.indicator_of_notMem h,mul_zero]
    dsimp only [ρ]
    rw [e,mul_div_cancel_right₀ _ n0.ne',div_self n0.ne',sub_self,mul_zero,add_zero]
  by_cases existsI : ∃ i,t∈U i
  · obtain ⟨i,I₀⟩ := existsI
    exact ⟨(read i I₀).symm ▸ (B i I₀).1,(read i I₀).symm ▸ (B i I₀).2,read⟩
  · have Z (i : I) : t∉U i := fun H=>existsI ⟨i,H⟩
    have n₀ : n t=0 := by
      change (∑ i,w i t)=0
      exact Finset.sum_eq_zero (fun i _=>Set.indicator_of_notMem (Z i) _)
    have E : ρ t=c := by simp only [ρ,n₀,div_zero,sub_zero,mul_one,zero_add]
    exact ⟨E.symm ▸ le_rfl,E.symm ▸ cC,fun i I₀=>False.elim (Z i I₀)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_measurable_native_speeds_patch_same_density
