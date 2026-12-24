import TOD2_NORM_ACTUAL_SPATIAL_MATRIX_DUAL_EXISTS_R3
import TOD2_NORM_AF_INVERSE_R2

/-! The actual b-dual is the explicit inverse spatial
matrix acting on b. This supplies a smooth choice instead
of selecting a pointwise witness independently. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4380

theorem norm_actual_near_cartesian_spatial_det_unit
    (h : Matrix (Fin 3) (Fin 3) ℝ)
    (near : ∀i j:Fin 3,|h i j-(if i=j then (1:ℝ) else 0)|≤1/12) :
    IsUnit h.det := by
  apply (Matrix.isUnit_iff_isUnit_det h).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  let L := Matrix.mulVecLin h
  change Function.Injective L
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro u hu
  rw [Submodule.mem_bot]
  have zero : h *ᵥ u=0 := LinearMap.mem_ker.mp hu
  have H := norm_actual_spatial_quadratic_positive_near_identity h near u
  rw [zero,dotProduct_zero] at H
  by_contra bad
  have nz : ∃i:Fin 3,u i≠0 := by
    by_contra! x
    exact bad (funext x)
  obtain ⟨i,hi⟩ := nz
  have c : 0<∑i:Fin 3,u i^2 := (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i))
  exact (not_lt_of_ge H) (mul_pos (by norm_num) c)

def normActualFixedSpatialShiftDual (h : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ) : Fin 3→ℝ :=
  h⁻¹ *ᵥ b

def normActualFixedSpatialShiftLength (h : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ) : ℝ :=
  Real.sqrt (b ⬝ᵥ normActualFixedSpatialShiftDual h b)

def normActualFixedSpatialLapse (f : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ) : ℝ :=
  Real.sqrt (f+(normActualFixedSpatialShiftLength h b)^2)

theorem norm_actual_fixed_spatial_shift_dual_reads
    (h : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ)
    (near : ∀i j:Fin 3,|h i j-(if i=j then (1:ℝ) else 0)|≤1/12) :
    h *ᵥ normActualFixedSpatialShiftDual h b=b := by
  unfold normActualFixedSpatialShiftDual
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (norm_actual_near_cartesian_spatial_det_unit h near),
    Matrix.one_mulVec]

end
end EMClassification
#print axioms EMClassification.norm_actual_near_cartesian_spatial_det_unit
#print axioms EMClassification.norm_actual_fixed_spatial_shift_dual_reads
