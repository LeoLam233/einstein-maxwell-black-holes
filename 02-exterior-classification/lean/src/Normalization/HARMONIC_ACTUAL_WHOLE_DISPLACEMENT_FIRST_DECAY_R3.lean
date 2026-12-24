import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_STATIONARY_CORRECTION_MAP_R3
import TOD2_NORM_HARMONIC_ACTUAL_SAME_INVERSE_FIRST_PRICE_R2

/-! First-order decay of the genuine harmonic displacement on the
real four-coordinate space, followed by a finite-norm inverse price. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_whole_displacement_first_derivative_decay
    (u:Ix4→SpaceModel→ℝ) (z:SpaceTimeModel) (δ C:ℝ) (C0:0≤C)
    (D:∀i:Ix4,DifferentiableAt ℝ (u i) (normOriginalRestDensitySpatialCL z))
    (Price:∀i:Ix4,∀j:Ix3,|graphDir (endUnitAxis j) (u i) (normOriginalRestDensitySpatialCL z)|≤
      C*normHarmonicRadius (normOriginalRestDensitySpatialCL z)^(-δ)) :
    ‖fderiv ℝ (normActualRestWholeHarmonicDisplacement u) z‖≤
      (C*normActualRestWholeShearBudget)*normHarmonicRadius (normOriginalRestDensitySpatialCL z)^(-δ) := by
  let L:=normOriginalRestDensitySpatialCL
  let p:=∑j:Ix3,‖normActualEuclideanAxisProjection j‖
  let ρ:=normHarmonicRadius (L z)^(-δ)
  let G (i:Ix4):=(fderiv ℝ (u i) (L z)).comp L
  let A (i:Ix4):=(G i).smulRight (eAxis i)
  have B (i:Ix4) : ‖fderiv ℝ (u i) (L z)‖≤C*ρ*p :=
    norm_actual_anchored_correction_gradient_CLM_price (u i) δ C (L z) (Price i)
  have d (i:Ix4) : HasFDerivAt (fun x=>u i (L x) • eAxis i) (A i) z :=
    ((D i).hasFDerivAt.comp z L.hasFDerivAt).smul_const (eAxis i)
  have E (s:Finset Ix4) : HasFDerivAt (fun x=>∑ i∈s,u i (L x) • eAxis i) (∑ i∈s,A i) z := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasFDerivAt_const _ _
    | @insert i s hi ih =>
      have H := (d i).add ih
      rw [Finset.sum_insert hi]
      apply H.congr_of_eventuallyEq
      filter_upwards [] with t
      rw [Finset.sum_insert hi]
      rfl
  have Fu : fderiv ℝ (normActualRestWholeHarmonicDisplacement u) z=∑ i:Ix4,A i :=
    (E Finset.univ).fderiv
  rw [Fu]
  refine (norm_sum_le _ _).trans ?_
  have c (i:Ix4) : ‖A i‖≤C*ρ*p*‖L‖*‖eAxis i‖ := by
    have H := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (u i) (L z)) L).trans
      (mul_le_mul_of_nonneg_right (B i) (norm_nonneg _))
    have k : 0≤C*ρ*p*‖L‖*‖eAxis i‖ := by
      have hr : 0≤ρ := Real.rpow_nonneg (norm_harmonic_radius_positive (L z)).le _
      have hp : 0≤p := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
      positivity
    apply (A i).opNorm_le_bound k
    intro x
    change ‖(G i x) • eAxis i‖≤_
    rw [norm_smul]
    have K := ((G i).le_opNorm x).trans (mul_le_mul_of_nonneg_right H (norm_nonneg x))
    calc
      _≤(C*ρ*p*‖L‖*‖x‖)*‖eAxis i‖ := mul_le_mul_of_nonneg_right K (norm_nonneg _)
      _=_ := by ring
  refine (Finset.sum_le_sum (fun i _=>c i)).trans_eq ?_
  rw [←Finset.mul_sum]
  unfold normActualRestWholeShearBudget L p ρ
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_whole_displacement_first_derivative_decay
