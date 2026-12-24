import C30RSeatEndsTheExactSignedNondegenerateSharpCornerOnItsTruePositiveAngularScreenHasItsInvertibleFourGramAndTheStrictInverseOfItsActualLogarithmicTimeCovector
namespace EMClassification.C30RSeatEnds
open Set Matrix Tod4 Tod3.StationaryRicci
open scoped BigOperators Matrix
noncomputable section
local notation "Ω" => (ℝ × ℝ)
local notation "Mat" => Matrix Ix4 Ix4 ℝ
/-- Columns are ∂/∂X⁰, ∂/∂X¹ and the two unchanged angular derivatives in (A,B,y),
where X⁰=(A−B)/2, X¹=(A+B)/2. -/
def c30rTod6RegularNormalColumns : Mat := !![1,1,0,0; -1,1,0,0; 0,0,1,0; 0,0,0,1]
def c30rTod6RegularRead (K : Mat) : Mat :=
 c30rTod6RegularNormalColumns.transpose * K * c30rTod6RegularNormalColumns
/-- The temporal covector dX⁰ in the original null coordinates. -/
def c30rTod6RegularTime : Ix4 → ℝ := originalCanonicalSharpLogCovector (1/2) (1/2)
def c30rTod6DiagonalScreen (L : ℝ) (G : Ω →L[ℝ] Ω →L[ℝ] ℝ) : Mat :=
 !![-L,0,0,0; 0,L,0,0; 0,0,G (1,0) (1,0),G (1,0) (0,1); 0,0,G (0,1) (1,0),G (0,1) (0,1)]
theorem c30rTod6_regular_axis_block_and_raised_time
 (γ : Ω →L[ℝ] Ω →L[ℝ] ℝ) (Y : Ω) (sym : ∀ u v, γ u v = γ v u)
 (pos : ∀ u, u ≠ 0 → 0 < γ u u) (l L : ℝ) (hl : 0 ≤ l) (hp : 0 < L) :
 let G := L • c30rTod5NativeSharpEndScreen γ Y l
 let K := originalCanonicalSharpNullScreenMatrix (L/2) G
 c30rTod6RegularRead K = c30rTod6DiagonalScreen L G ∧
 c30rTod6RegularTime ⬝ᵥ (K⁻¹ *ᵥ c30rTod6RegularTime) = -(1/L) := by
 intro G K
 constructor
 · ext i j
   fin_cases i <;> fin_cases j <;>
    norm_num [c30rTod6RegularRead,c30rTod6RegularNormalColumns,K,
      originalCanonicalSharpNullScreenMatrix,c30rTod6DiagonalScreen,
      Matrix.mul_apply,Fin.sum_univ_four] <;> ring
 · have h := the_actual_rank_one_non_degenerate_normal_model_has_its_true_nonsingular_angular_block_and_the_exact_negative_logarithmic_inverse_for_every_deformation_parameter γ Y sym pos l L (L/2) (1/2) (1/2) hl hp (half_pos hp) (by norm_num) (by norm_num)
   calc
     _ = -(2*(1/2:ℝ)*(1/2)/(L/2)) := h.2.1
     _ = -(1/L) := by field_simp [hp.ne'] <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_regular_axis_block_and_raised_time
