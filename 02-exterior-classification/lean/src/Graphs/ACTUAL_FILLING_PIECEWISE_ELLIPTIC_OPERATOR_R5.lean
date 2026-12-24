import TOD4_GRAPH_ACTUAL_FILLING_BLOCK_OPERATOR_R4
import TOD4_GRAPH_ACTUAL_CLOSED_VARIATIONAL_INVERSE_R4

/-! The actual finite-chart principal matrices furnish the single
measured operator of the normalized variational inverse. Off an
active coordinate region the spare block is κI and cannot alter
the physical energy because its weighted gradient is zero. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix TopologicalSpace
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section

variable {B ι : Type*} [MeasurableSpace B] [Fintype ι]

def actualFillingChartBlock (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (x : B) (k : ι) : Matrix Ix3 Ix3 ℝ := by
  classical
  exact (S k).piecewise (fun y=>a y k) (fun _=>κ • (1:Matrix Ix3 Ix3 ℝ)) x

omit [MeasurableSpace B] [Fintype ι] in
theorem actualFilling_chart_block_selected_physical
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ) (x : B) (k : ι) (hx : x∈S k) :
    actualFillingChartBlock S a κ x k=a x k := by
  classical
  simp [actualFillingChartBlock,hx]

theorem actualFilling_chart_block_measured_uniform
    (μ : Measure B) (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ)
    (Sm : ∀ k,MeasurableSet (S k)) (aM : ∀ k i j,Measurable (fun x=>a x k i j))
    (κ K : ℝ) (κ₀ : 0<κ) (κK : κ≤K)
    (aB : ∀ x k,x∈S k → ∀ i j,|a x k i j|≤K)
    (aE : ∀ x k,x∈S k → ∀ v : Ix3→ℝ,κ*(∑ i,(v i)^2)≤
      ∑ i,∑ j,a x k i j*v j*v i) :
    let A := fun x=>actualFillingBlockOperator (actualFillingChartBlock S a κ x)
    let C := K*∑ k : ι,∑ i : Ix3,∑ j : Ix3,‖actualFillingBlockRank k i j‖
    0≤C ∧ AEStronglyMeasurable A μ ∧ (∀ᵐ x ∂μ,‖A x‖≤C) ∧
      ∀ᵐ x ∂μ,∀ v : ActualFillingGradientSlots ι,κ * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v := by
  classical
  intro A C
  have C₀ : 0≤C := mul_nonneg (κ₀.le.trans κK)
    (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))))
  have hM (k : ι) (i j : Ix3) : Measurable (fun x=>actualFillingChartBlock S a κ x k i j) := by
    let _ : DecidablePred (fun x : B=>x∈S k) := fun _=>Classical.propDecidable _
    have H : Measurable ((S k).piecewise (fun x=>a x k i j)
        (fun _ : B=>(κ • (1:Matrix Ix3 Ix3 ℝ)) i j)) :=
      (aM k i j).piecewise (Sm k) measurable_const
    have E : (fun x=>actualFillingChartBlock S a κ x k i j)=
        (S k).piecewise (fun x=>a x k i j) (fun _ =>(κ • (1:Matrix Ix3 Ix3 ℝ)) i j) := by
      funext x
      by_cases hx : x∈S k <;> simp [actualFillingChartBlock,hx]
    rw [E]
    exact H
  have hB (x : B) (k : ι) (i j : Ix3) : |actualFillingChartBlock S a κ x k i j|≤K := by
    by_cases hx : x∈S k
    · simpa only [actualFilling_chart_block_selected_physical S a κ x k hx] using aB x k hx i j
    · simp only [actualFillingChartBlock,Set.piecewise_eq_of_notMem _ _ _ hx,Matrix.smul_apply,
        smul_eq_mul,Matrix.one_apply]
      by_cases h : i=j
      · simp [h,abs_of_pos κ₀,κK]
      · simp [h,κ₀.le.trans κK]
  have hE (x : B) (k : ι) (v : Ix3→ℝ) : κ*(∑ i : Ix3,(v i)^2)≤
      ∑ i : Ix3,∑ j : Ix3,actualFillingChartBlock S a κ x k i j*v j*v i := by
    by_cases hx : x∈S k
    · simpa only [actualFilling_chart_block_selected_physical S a κ x k hx] using aE x k hx v
    · apply le_of_eq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [actualFillingChartBlock,hx]
        ring
      · intro j _ hij
        have h : i≠j := Ne.symm hij
        simp [actualFillingChartBlock,hx,h]
      · simp
  exact ⟨C₀,(actualFilling_actual_block_operator_measurable _ hM).aestronglyMeasurable,
    Eventually.of_forall (fun x=>actualFilling_actual_block_operator_norm _ K (hB x)),
    Eventually.of_forall (fun x v=>actualFilling_actual_block_operator_elliptic _ κ (hE x) v)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_chart_block_measured_uniform
