import TOD6_HORIZON_CLM_TENDSTO_THREE_READS_R2
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Set Function
open scoped BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

/-- The operator norm of the actual Fréchet derivative is exactly
the Euclidean squared sum of its original three written readings. -/
theorem horizon_written_dual_euclidean_square (D : SpaceModel →L[ℝ] ℝ) :
    ‖D‖^2 = ∑ i : Fin 3, (D ((EuclideanSpace.basisFun (Fin 3) ℝ) i))^2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let a : SpaceModel := WithLp.toLp 2 (fun i => D (b i))
  have hAxis (i : Fin 3) : (innerSL ℝ a) (b i) = D (b i) := by
    rw [innerSL_apply_apply,real_inner_comm,← b.repr_apply_apply]
    rfl
  have hD : innerSL ℝ a = D := by
    ext x
    have hx : (∑ i : Fin 3, x i • b i) = x := by
      simpa only [b,EuclideanSpace.basisFun_repr] using b.sum_repr x
    calc
      _ = innerSL ℝ a (∑ i : Fin 3, x i • b i) := congrArg (innerSL ℝ a) hx.symm
      _ = D (∑ i : Fin 3, x i • b i) := by simp only [map_sum,map_smul,hAxis]
      _ = _ := congrArg D hx
  have hDN : ‖D‖ = ‖a‖ := hD ▸ innerSL_apply_norm ℝ a
  rw [hDN]
  -- Keep the D readings on the right in their exact coordinates.
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) a
  simpa only [Real.norm_eq_abs,sq_abs,a,b] using h

end
end EMClassification
#print axioms EMClassification.horizon_written_dual_euclidean_square