import TOD2_NORM_HARMONIC_ACTUAL_FOUR_NATIVE_CORRECTIONS
import TOD2_NORM_HARMONIC_ACTUAL_GLOBAL_ORBIT_SHEAR_R3
import Mathlib.Analysis.Calculus.MeanValue

/-! From the genuine individual scalar gradients to a small
same-coordinate displacement, its global triangular invertibility,
and an exterior radius which still refers to the same end. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

def normOriginalRestHarmonicSpatialDisplacement (u:Ix4→SpaceModel→ℝ) (x:SpaceModel) : SpaceModel :=
  ∑i:Ix3,u i.succ x • endUnitAxis i

def normOriginalRestShearBudget : ℝ :=
  (∑i:Ix3,‖normActualEuclideanAxisProjection i‖)*(∑i:Ix3,‖endUnitAxis i‖)

theorem norm_original_rest_shear_budget_nonneg : 0≤normOriginalRestShearBudget :=
  mul_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (Finset.sum_nonneg (fun _ _=>norm_nonneg _))

theorem norm_original_rest_harmonic_spatial_displacement_coord
    (u:Ix4→SpaceModel→ℝ) (x:SpaceModel) (i:Ix3) :
    normOriginalRestHarmonicSpatialDisplacement u x i=u i.succ x := by
  unfold normOriginalRestHarmonicSpatialDisplacement
  let P:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) i
  change P (∑j:Ix3,u j.succ x • endUnitAxis j)=_
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · rw [map_smul]
    simp [P,endUnitAxis]
  · intro j _ J
    rw [map_smul]
    simp [P,endUnitAxis,J]
  · simp

theorem norm_actual_original_rest_correction_vector_small_lipschitz
    (u:Ix4→SpaceModel→ℝ) (δ C:ℝ) (δ0:0≤δ) (C0:0≤C)
    (H:∀i:Ix4,ContDiff ℝ 2 (u i))
    (G:∀i j:Ix3,∀x,|graphDir (endUnitAxis j) (u i.succ) x|≤C*normHarmonicRadius x^(-δ)) :
    LipschitzWith ⟨C*normOriginalRestShearBudget,mul_nonneg C0 norm_original_rest_shear_budget_nonneg⟩
      (normOriginalRestHarmonicSpatialDisplacement u) := by
  let P:=∑j:Ix3,‖normActualEuclideanAxisProjection j‖
  have P0 : 0≤P := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have b (i:Ix3) (x:SpaceModel) : ‖fderiv ℝ (u i.succ) x‖≤C*P := by
    have R : 1≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith [norm_nonneg x]
    have R' : normHarmonicRadius x^(-δ)≤1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le R (neg_nonpos.mpr δ0)
    have Z := norm_actual_anchored_correction_gradient_CLM_price (u i.succ) δ C x (fun j=>G i j x)
    exact Z.trans (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left R' C0) P0)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  unfold normOriginalRestHarmonicSpatialDisplacement
  rw [←Finset.sum_sub_distrib]
  simp only [←sub_smul]
  refine (norm_sum_le _ _).trans ?_
  have K(i:Ix3) : ‖u i.succ x-u i.succ y‖≤C*P*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (f:=u i.succ) (fun z _=>(H i.succ).differentiable (by norm_num) z)
      (fun z _=>b i z) (convex_univ : Convex ℝ (Set.univ:Set SpaceModel)) (mem_univ y) (mem_univ x)
  simp only [norm_smul]
  have Z := Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset Ix3))=>
    mul_le_mul_of_nonneg_right (K i) (norm_nonneg (endUnitAxis i)))
  refine Z.trans_eq ?_
  change _=(C*normOriginalRestShearBudget)*‖x-y‖
  rw [←Finset.mul_sum]
  unfold normOriginalRestShearBudget P
  ring

theorem norm_actual_original_rest_same_shear_exterior_covers_far
    (U:SpaceModel→SpaceModel) (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q U) (U0:U 0=0)
    (R:ℝ) (y:SpaceModel) (Y:(1+(q:ℝ))*R<‖y‖) :
    R<‖normActualRestSpatialInverse U q q1 L y‖ := by
  let x:=normActualRestSpatialInverse U q q1 L y
  have X : x+U x=y := (norm_actual_rest_spatial_inverse_two_exact_identities U q q1 L).1 y
  have B := L.dist_le_mul x 0
  rw [U0,dist_zero_right,dist_zero_right] at B
  have W : ‖y‖≤(1+(q:ℝ))*‖x‖ := by
    rw [←X]
    exact (norm_add_le _ _).trans (by linarith only [B])
  exact lt_of_mul_lt_mul_left (Y.trans_le W) (by exact add_nonneg zero_le_one q.2)

end
end EMClassification
#print axioms EMClassification.norm_original_rest_harmonic_spatial_displacement_coord
#print axioms EMClassification.norm_actual_original_rest_correction_vector_small_lipschitz
#print axioms EMClassification.norm_actual_original_rest_same_shear_exterior_covers_far

