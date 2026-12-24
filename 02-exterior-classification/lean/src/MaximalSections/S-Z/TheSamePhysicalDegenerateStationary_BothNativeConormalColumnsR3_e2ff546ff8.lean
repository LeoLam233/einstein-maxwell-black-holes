import TOD4_TOD5_GRAPH_ACTUAL_THE_COROTATING_DEGENERATE_MODEL_HAS_TIME_INDEPENDENT_DENSITY_AND_UNSHIFTED_INVERSE_CLOCK_R2
import TOD4_GRAPH_MEAN_CURVATURE_R8
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function Matrix
open scoped BigOperators Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The original stationary angular reindexing has exactly the physical
column x W+Y. The radial differential is unchanged, also on the model
cap whose coefficient x is the rounded positive radius at the event. -/
def c30rTod5DegenerateStationaryShear (x : ℝ) (W Y : Fin 2→ℝ) : Matrix Ix4 Ix4 ℝ :=
  !![1,0,0,0;0,1,0,0;x*W 0+Y 0,0,1,0;x*W 1+Y 1,0,0,1]

def c30rTod5DegenerateStationaryDiagonal (Γ x : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Ix4 Ix4 ℝ :=
  !![-(Γ*x^2),0,0,0;0,Γ/x^2,0,0;0,0,γ 0 0,γ 0 1;0,0,γ 1 0,γ 1 1]

def c30rTod5DegenerateStationaryPhysicalMatrix
    (Γ x : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (W Y : Fin 2→ℝ) : Matrix Ix4 Ix4 ℝ :=
  let A := c30rTod5DegenerateStationaryShear x W Y
  A.transpose * c30rTod5DegenerateStationaryDiagonal Γ x γ * A

private theorem c30rTod5DegenerateStationaryShearDet (x : ℝ) (W Y : Fin 2→ℝ) :
    (c30rTod5DegenerateStationaryShear x W Y).det=1 := by
  let J := c30rTod5DegenerateStationaryShear x W Y
  have D : J.submatrix Fin.succ Fin.succ=(1:Matrix Ix3 Ix3 ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,c30rTod5DegenerateStationaryShear,Matrix.one_apply]
  have U0 : J 0 0=1 := rfl
  have U1 (j : Ix3) : J 0 j.succ=0 := by fin_cases j <;> rfl
  change J.det=1
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [U0,U1,D]

/-- Determinant and the two inverse columns are computed from the very
same native physical matrix; no independent lapse, pressure, inverse or
density is put on a collar. The angular entries of the time column keep
both true angular velocities. -/
theorem c30rTod5_the_same_degenerate_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
    (Γ x : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (W Y : Fin 2→ℝ)
    (Γ₀ : 0<Γ) (x₀ : 0<x) (γ₀ : 0<γ.det) :
    let M := c30rTod5DegenerateStationaryPhysicalMatrix Γ x γ W Y
    M.det= -Γ^2*γ.det ∧ Real.sqrt (-M.det)=Γ*Real.sqrt γ.det ∧
    (∀ i,(M⁻¹) i 0=(![(-1)/(Γ*x^2),0,(x*W 0+Y 0)/(Γ*x^2),(x*W 1+Y 1)/(Γ*x^2)] : Ix4→ℝ) i) ∧
    (∀ i,(M⁻¹) i 1=(![0,x^2/Γ,0,0] : Ix4→ℝ) i) := by
  intro M
  let J := c30rTod5DegenerateStationaryShear x W Y
  let D := c30rTod5DegenerateStationaryDiagonal Γ x γ
  have JU : J.det=1 := c30rTod5DegenerateStationaryShearDet x W Y
  have d0 : D.det= -Γ^2*γ.det := by
    have Dread : D=actualGraphOneAxisBlock (-(Γ*x^2)) (actualGraphOneAxisBlock (Γ/x^2) γ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [Dread,actualGraph_one_axis_block_exact_determinant,actualGraph_one_axis_block_exact_determinant]
    field_simp [x₀.ne']
  have dm : M.det= -Γ^2*γ.det := by
    change (J.transpose*D*J).det=_
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,JU,d0,one_mul,mul_one]
  have neg : M.det<0 := by rw [dm]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos Γ₀)) γ₀
  have inv : M⁻¹*M=1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr neg.ne)
  let b₀ : Ix4→ℝ := ![(-1)/(Γ*x^2),0,(x*W 0+Y 0)/(Γ*x^2),(x*W 1+Y 1)/(Γ*x^2)]
  let b₁ : Ix4→ℝ := ![0,x^2/Γ,0,0]
  let j₀ : Ix4→ℝ := ![(-1)/(Γ*x^2),0,0,0]
  let j₁ : Ix4→ℝ := ![0,x^2/Γ,0,0]
  let v₀ : Ix4→ℝ := ![1,0,0,0]
  let v₁ : Ix4→ℝ := ![0,1,0,0]
  have jb₀ : J *ᵥ b₀=j₀ := by
    funext i
    fin_cases i <;>
      simp [J,c30rTod5DegenerateStationaryShear,b₀,j₀,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring
  have jb₁ : J *ᵥ b₁=j₁ := by
    funext i
    fin_cases i <;> simp [J,c30rTod5DegenerateStationaryShear,b₁,j₁,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have Dj₀ : D *ᵥ j₀=v₀ := by
    funext i
    fin_cases i <;>
      simp [D,c30rTod5DegenerateStationaryDiagonal,actualGraphOneAxisBlock,j₀,v₀,Matrix.mulVec,
        dotProduct,Fin.sum_univ_four,Γ₀.ne',x₀.ne'] <;> field_simp [Γ₀.ne',x₀.ne']
  have Dj₁ : D *ᵥ j₁=v₁ := by
    funext i
    fin_cases i <;>
      simp [D,c30rTod5DegenerateStationaryDiagonal,actualGraphOneAxisBlock,j₁,v₁,Matrix.mulVec,
        dotProduct,Fin.sum_univ_four,Γ₀.ne',x₀.ne'] <;> field_simp [Γ₀.ne',x₀.ne']
  have t₀ : J.transpose *ᵥ v₀=v₀ := by
    funext i
    fin_cases i <;> simp [J,c30rTod5DegenerateStationaryShear,v₀,Matrix.transpose_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have t₁ : J.transpose *ᵥ v₁=v₁ := by
    funext i
    fin_cases i <;> simp [J,c30rTod5DegenerateStationaryShear,v₁,Matrix.transpose_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have Mb₀ : M *ᵥ b₀=v₀ := by
    change ((J.transpose*D)*J)*ᵥb₀=_
    rw [←Matrix.mulVec_mulVec,jb₀,←Matrix.mulVec_mulVec,Dj₀,t₀]
  have Mb₁ : M *ᵥ b₁=v₁ := by
    change ((J.transpose*D)*J)*ᵥb₁=_
    rw [←Matrix.mulVec_mulVec,jb₁,←Matrix.mulVec_mulVec,Dj₁,t₁]
  have c₀ : M⁻¹ *ᵥ v₀=b₀ := by rw [←Mb₀,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  have c₁ : M⁻¹ *ᵥ v₁=b₁ := by rw [←Mb₁,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  refine ⟨dm,?_,?_,?_⟩
  · rw [dm,neg_mul,neg_neg,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq Γ₀.le]
  · intro i
    have h := congrFun c₀ i
    simpa [v₀,b₀,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using h
  · intro i
    have h := congrFun c₁ i
    simpa [v₁,b₁,Matrix.mulVec,dotProduct,Fin.sum_univ_four] using h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_degenerate_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns