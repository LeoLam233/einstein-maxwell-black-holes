import TOD6_HORIZON_WRITTEN_DUAL_EUCLIDEAN_SQUARE_R2
import TOD6_HORIZON_MOSER_ACTUAL_SQUARED_POWER_FDERIV
import TOD6_HORIZON_LOG_VECTOR_CUTOFF_BOUND_R2

open Set Function
open scoped BigOperators RealInnerProductSpace
namespace EMClassification
noncomputable section

def horizonWrittenDualVector (D : SpaceModel →L[ℝ] ℝ) : SpaceModel :=
  WithLp.toLp 2 (fun i => D ((EuclideanSpace.basisFun (Fin 3) ℝ) i))

theorem horizon_written_dual_inner_read (a : SpaceModel) (D : SpaceModel →L[ℝ] ℝ) :
    inner ℝ a (horizonWrittenDualVector D) =
      ∑ i : Fin 3, a i * D ((EuclideanSpace.basisFun (Fin 3) ℝ) i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,horizonWrittenDualVector,WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem horizon_written_dual_vector_norm (D : SpaceModel →L[ℝ] ℝ) :
    ‖horizonWrittenDualVector D‖ = ‖D‖ := by
  have h0 : ‖horizonWrittenDualVector D‖^2 = ‖D‖^2 := by
    rw [horizon_written_dual_euclidean_square]
    simpa only [horizonWrittenDualVector,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (horizonWrittenDualVector D))
  have hM : (‖horizonWrittenDualVector D‖-‖D‖)*(‖horizonWrittenDualVector D‖+‖D‖) = 0 := by
    nlinarith only [h0]
  rcases mul_eq_zero.mp hM with h | h
  · linarith only [h]
  · linarith only [h,norm_nonneg (horizonWrittenDualVector D),norm_nonneg D]

theorem horizon_written_dual_vector_add_smul (D E : SpaceModel →L[ℝ] ℝ) (a b : ℝ) :
    horizonWrittenDualVector (a • D+b • E) = a • horizonWrittenDualVector D+b • horizonWrittenDualVector E := by
  ext i
  rfl

theorem horizon_written_dual_vector_zero :
    horizonWrittenDualVector (0 : SpaceModel →L[ℝ] ℝ) = 0 := by
  ext i
  rfl

end
end EMClassification
#print axioms EMClassification.horizon_written_dual_inner_read
#print axioms EMClassification.horizon_written_dual_vector_norm
#print axioms EMClassification.horizon_written_dual_vector_add_smul
#print axioms EMClassification.horizon_written_dual_vector_zero