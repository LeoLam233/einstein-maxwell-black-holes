import TOD2_NORM_HARMONIC_ACTUAL_TRUE_CORRECTION_VECTOR_LIPSCHITZ_R3
import TOD2_NORM_HARMONIC_ACTUAL_ALL_FOUR_DENSITY_WAVES_R4

/-! Whole-space displacement of all four literal harmonic
coordinates. It needs only the same three spatial derivative
prices and is exactly independent of the original stationary time. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

def normActualRestWholeHarmonicDisplacement (u:Ix4→SpaceModel→ℝ) (x:SpaceTimeModel) : SpaceTimeModel :=
  ∑i:Ix4,u i (normOriginalRestDensitySpatialCL x) • eAxis i

def normActualRestWholeHarmonicCoordinates (u:Ix4→SpaceModel→ℝ) (x:SpaceTimeModel) : SpaceTimeModel :=
  x+normActualRestWholeHarmonicDisplacement u x

def normActualRestWholeShearBudget : ℝ :=
  (∑i:Ix3,‖normActualEuclideanAxisProjection i‖)*‖normOriginalRestDensitySpatialCL‖*(∑i:Ix4,‖eAxis i‖)

theorem norm_actual_rest_whole_shear_budget_nonneg : 0≤normActualRestWholeShearBudget :=
  mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (norm_nonneg _))
    (Finset.sum_nonneg (fun _ _=>norm_nonneg _))

theorem norm_actual_rest_whole_harmonic_coord_reads_exactly_four_waves
    (u:Ix4→SpaceModel→ℝ) (x:SpaceTimeModel) (i:Ix4) :
    normActualRestWholeHarmonicCoordinates u x i=normOriginalRestCorrectedCoordinate i (u i) x := by
  let P:=axisRead i
  unfold normActualRestWholeHarmonicCoordinates normOriginalRestCorrectedCoordinate normActualRestWholeHarmonicDisplacement
  change P (x+∑j:Ix4,u j (normOriginalRestDensitySpatialCL x) • eAxis j)=_
  rw [map_add,map_sum]
  apply congrArg (fun z:ℝ=>P x+z)
  rw [Finset.sum_eq_single i]
  · rw [map_smul]
    simp [P,axisRead,eAxis]
  · intro j _ J
    rw [map_smul]
    simp [P,axisRead,eAxis,Ne.symm J]
  · simp

theorem norm_actual_rest_whole_harmonic_coordinates_commute_time
    (u:Ix4→SpaceModel→ℝ) (x:SpaceTimeModel) (t:ℝ) :
    normActualRestWholeHarmonicCoordinates u (x+t • eAxis 0)=normActualRestWholeHarmonicCoordinates u x+t • eAxis 0 := by
  have A : normOriginalRestDensitySpatialCL (x+t • eAxis 0)=normOriginalRestDensitySpatialCL x := by
    rw [map_add,map_smul,norm_original_actual_rest_density_spatialCL_zero,smul_zero,add_zero]
  unfold normActualRestWholeHarmonicCoordinates normActualRestWholeHarmonicDisplacement
  rw [A]
  abel

theorem norm_actual_rest_whole_harmonic_same_spatial_shear
    (u:Ix4→SpaceModel→ℝ) (x:SpaceTimeModel) :
    normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u x)=
      normOriginalRestDensitySpatialCL x+normOriginalRestHarmonicSpatialDisplacement u (normOriginalRestDensitySpatialCL x) := by
  unfold normActualRestWholeHarmonicCoordinates normActualRestWholeHarmonicDisplacement
    normOriginalRestHarmonicSpatialDisplacement
  rw [map_add,map_sum,Fin.sum_univ_succ,map_smul,norm_original_actual_rest_density_spatialCL_zero,smul_zero,zero_add]
  apply congrArg (fun z:SpaceModel=>normOriginalRestDensitySpatialCL x+z)
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,norm_original_actual_rest_density_spatialCL_succ]

theorem norm_actual_rest_whole_harmonic_displacement_small_lipschitz
    (u:Ix4→SpaceModel→ℝ) (δ C:ℝ) (δ0:0≤δ) (C0:0≤C)
    (H:∀i:Ix4,ContDiff ℝ 2 (u i))
    (G:∀i:Ix4,∀j:Ix3,∀x,|graphDir (endUnitAxis j) (u i) x|≤C*normHarmonicRadius x^(-δ)) :
    LipschitzWith ⟨C*normActualRestWholeShearBudget,mul_nonneg C0 norm_actual_rest_whole_shear_budget_nonneg⟩
      (normActualRestWholeHarmonicDisplacement u) := by
  let P:=∑j:Ix3,‖normActualEuclideanAxisProjection j‖
  let L:=normOriginalRestDensitySpatialCL
  have P0 : 0≤P := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have b (i:Ix4) (x:SpaceModel) : ‖fderiv ℝ (u i) x‖≤C*P := by
    have R : 1≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith [norm_nonneg x]
    have R' : normHarmonicRadius x^(-δ)≤1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le R (neg_nonpos.mpr δ0)
    have Z := norm_actual_anchored_correction_gradient_CLM_price (u i) δ C x (fun j=>G i j x)
    exact Z.trans (mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left R' C0) P0)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  unfold normActualRestWholeHarmonicDisplacement
  rw [←Finset.sum_sub_distrib]
  simp only [←sub_smul]
  refine (norm_sum_le _ _).trans ?_
  have K (i:Ix4) : ‖u i (L x)-u i (L y)‖≤C*P*‖L‖*‖x-y‖ := by
    have H' := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f:=u i) (fun z _=>(H i).differentiable (by norm_num) z)
      (fun z _=>b i z) (convex_univ : Convex ℝ (Set.univ:Set SpaceModel)) (mem_univ (L y)) (mem_univ (L x))
    refine H'.trans ?_
    rw [←map_sub]
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left (L.le_opNorm (x-y)) (mul_nonneg C0 P0))
  simp only [norm_smul]
  have Z := Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset Ix4))=>
    mul_le_mul_of_nonneg_right (K i) (norm_nonneg (eAxis i)))
  refine Z.trans_eq ?_
  change _=(C*normActualRestWholeShearBudget)*‖x-y‖
  rw [←Finset.mul_sum]
  unfold normActualRestWholeShearBudget P L
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_whole_harmonic_coord_reads_exactly_four_waves
#print axioms EMClassification.norm_actual_rest_whole_harmonic_same_spatial_shear
#print axioms EMClassification.norm_actual_rest_whole_harmonic_displacement_small_lipschitz

