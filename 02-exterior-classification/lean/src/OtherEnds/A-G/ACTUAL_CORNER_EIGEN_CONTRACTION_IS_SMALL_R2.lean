import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_AF_PAIR_LIMIT_R2
open Set Filter Function
open scoped Topology Matrix BigOperators
namespace EMClassification

/-- In a fixed original-end coframe an exact eigenline contraction
goes to zero when its physical eigenvalue does. The limiting raised
line and its lowered one may differ before taking the limit. -/
theorem other_end_actual_eigenline_contraction_tends_to_zero
    {X : Type*} (l : Filter X)
    (F g : X → Matrix Ix4 Ix4 ℝ) (k : X → Ix4 → ℝ) (μ : X → ℝ)
    (gstar : Matrix Ix4 Ix4 ℝ) (u : Ix4 → ℝ)
    (hG : ∀ i j, Tendsto (fun x => g x i j) l (𝓝 (gstar i j)))
    (hK : ∀ i, Tendsto (fun x => k x i) l (𝓝 (u i)))
    (hμ : Tendsto μ l (𝓝 0))
    (hEig : ∀ j, ∀ᶠ x in l, ∑ i, k x i * F x i j = μ x * ∑ i, k x i * g x i j) :
    ∀ j, Tendsto (fun x => ∑ i, k x i * F x i j) l (𝓝 0) := by
  intro j
  have hLow : Tendsto (fun x => ∑ i, k x i * g x i j) l (𝓝 (∑ i, u i * gstar i j)) :=
    tendsto_finsetSum _ (fun i _ => (hK i).mul (hG i j))
  have hProd : Tendsto (fun x => μ x * ∑ i, k x i * g x i j) l (𝓝 0) := by
    simpa only [zero_mul] using hμ.mul hLow
  exact hProd.congr' ((hEig j).mono (fun _ h => h.symm))

end EMClassification
#print axioms EMClassification.other_end_actual_eigenline_contraction_tends_to_zero
