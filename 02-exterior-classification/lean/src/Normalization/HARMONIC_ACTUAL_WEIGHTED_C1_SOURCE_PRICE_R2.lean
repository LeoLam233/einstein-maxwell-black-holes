import TOD2_NORM_HARMONIC_ACTUAL_WEIGHTED_TWO_POINT_GLOBAL_R2
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual scaled-C¹ tail data automatically produce the capped
weighted Cα source cost, with a constant chosen before the cutoff
radius. This pays the original coefficient perturbation terms. -/
namespace EMClassification
open Set Filter Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_same_radius_first_derivative_price
    (f:SpaceModel→ℝ) (p α A:ℝ) (p0:0≤p) (a0:0≤α) (a1:α≤1) (A0:0≤A)
    (F:Differentiable ℝ f)
    (V:∀x,|f x|≤A*normHarmonicRadius x^(-p))
    (D:∀x,‖fderiv ℝ f x‖≤A*normHarmonicRadius x^(-p-1)) :
    NormHarmonicSourcePrice p α ((1+(2:ℝ)^(p+1)+2*(2:ℝ)^α)*A) f := by
  let B := A*(2:ℝ)^(p+1)
  have B0 : 0≤B := by unfold B;positivity
  have H (x y:SpaceModel) (Y:‖x-y‖≤normHarmonicRadius x/2) :
      |f x-f y|≤B*(normHarmonicRadius x^(-p)*(‖x-y‖/normHarmonicRadius x)^α) := by
    let ρ := normHarmonicRadius x
    let s := closedBall x (ρ/2)
    have R := norm_harmonic_radius_positive x
    have hρ : 0<ρ/2 := by positivity
    have X : x∈s := by simpa only [s,mem_closedBall,dist_self] using hρ.le
    have YY : y∈s := by simpa only [s,mem_closedBall,dist_eq_norm,norm_sub_rev] using Y
    have D' (z:SpaceModel) (Z:z∈s) : ‖fderiv ℝ f z‖≤A*(ρ/2)^(-p-1) := by
      have t : ‖x‖≤‖z‖+‖z-x‖ := by
        have M := norm_sub_le z (z-x)
        rwa [show z-(z-x)=x by abel] at M
      have T : ‖z-x‖≤ρ/2 := by simpa only [s,mem_closedBall,dist_eq_norm] using Z
      have L : ρ/2≤normHarmonicRadius z := by
        unfold ρ normHarmonicRadius at *
        linarith only [t,T]
      exact (D z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hρ L (by linarith only [p0])) A0)
    have U := (convex_closedBall x (ρ/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _=>F z) D' X YY
    rw [Real.norm_eq_abs,abs_sub_comm,norm_sub_rev] at U
    have q0 : 0≤‖x-y‖/ρ := div_nonneg (norm_nonneg _) R.le
    have q1 : ‖x-y‖/ρ≤1 := (div_le_one R).2 (by linarith only [Y,R])
    have Q : ‖x-y‖/ρ≤(‖x-y‖/ρ)^α := by
      by_cases h:‖x-y‖/ρ=0
      · rw [h]
        exact Real.rpow_nonneg (le_refl (0:ℝ)) α
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne q0 (Ne.symm h)) q1 a1
    refine U.trans ?_
    have E : A*(ρ/2)^(-p-1)*‖x-y‖=B*(ρ^(-p)*(‖x-y‖/ρ)) := by
      rw [show -p-1= -(p+1) by ring,Real.div_rpow R.le (by norm_num),
        Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
      have J : ρ^(-(p+1))=ρ^(-p)*ρ⁻¹ := by
        rw [show -(p+1)= -p+(-1) by ring,Real.rpow_add R,Real.rpow_neg_one]
      rw [J]
      unfold B
      rw [div_eq_mul_inv]
      ring
    rw [E]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Q (Real.rpow_nonneg R.le _)) B0
  have R := norm_actual_harmonic_global_price_from_scaled_near f p α 2 A B p0 a0
    (by norm_num) A0 B0 V H
  convert R using 1
  unfold B
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_same_radius_first_derivative_price
