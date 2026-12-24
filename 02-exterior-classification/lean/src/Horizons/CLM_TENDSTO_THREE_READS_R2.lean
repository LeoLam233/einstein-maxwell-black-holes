import MODEL_FOUNDATION_R3
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- In the actual three-dimensional chart, convergence of the
three fixed directional reads is convergence of the whole Fréchet
derivative, by a finite basis expansion in the same operator norm. -/
theorem horizon_written_CLM_tendsto_of_three_reads
    {α : Type*} {F : Filter α}
    (A : α → SpaceModel →L[ℝ] ℝ) (A₀ : SpaceModel →L[ℝ] ℝ)
    (h : ∀ i : Fin 3, Tendsto (fun n => A n ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      F (𝓝 (A₀ ((EuclideanSpace.basisFun (Fin 3) ℝ) i)))) :
    Tendsto A F (𝓝 A₀) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let p (i : Fin 3) : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hExpand (L : SpaceModel →L[ℝ] ℝ) : (∑ i : Fin 3, L (b i) • p i) = L := by
    ext x
    have hx : (∑ i : Fin 3, x i • b i) = x := by
      simpa only [b,EuclideanSpace.basisFun_repr] using b.sum_repr x
    calc
      _ = ∑ i : Fin 3, x i • L (b i) := by
        simp only [sum_apply,smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        change L (b i) * x i = x i * L (b i)
        exact mul_comm _ _
      _ = L (∑ i : Fin 3, x i • b i) := by simp only [map_sum,map_smul]
      _ = L x := congrArg L hx
  have hS : Tendsto (fun n => ∑ i : Fin 3, A n (b i) • p i) F
      (𝓝 (∑ i : Fin 3, A₀ (b i) • p i)) :=
    tendsto_finsetSum _ (fun i _ => (h i).smul tendsto_const_nhds)
  rw [hExpand A₀] at hS
  exact hS.congr' (Eventually.of_forall fun n => hExpand (A n))

end
end EMClassification
#print axioms EMClassification.horizon_written_CLM_tendsto_of_three_reads