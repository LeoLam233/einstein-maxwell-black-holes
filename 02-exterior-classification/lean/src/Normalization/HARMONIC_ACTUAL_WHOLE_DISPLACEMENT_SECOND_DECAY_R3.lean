import TOD2_NORM_HARMONIC_ACTUAL_SPATIAL_HESSIAN_FROM_TRUE_AXES
import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_DISPLACEMENT_FIRST_DECAY_R3

/-! All four real spatial second derivatives give a genuine weighted
second differential of the one stationary spacetime displacement. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "CL" => (SpaceTimeModel→L[ℝ]SpaceTimeModel)
local notation "C3" => (SpaceModel→L[ℝ]ℝ)

def normActualWholeShearHessianBudget : ℝ :=
  (∑j:Ix3,‖normActualEuclideanAxisProjection j‖)^2*
    ‖normOriginalRestDensitySpatialCL‖^2*(∑i:Ix4,‖eAxis i‖)

theorem norm_actual_whole_shear_hessian_budget_nonneg : 0≤normActualWholeShearHessianBudget := by
  unfold normActualWholeShearHessianBudget
  positivity

def normActualLiftSpatialCovector (i:Ix4) : C3→L[ℝ]CL := by
  let L:=normOriginalRestDensitySpatialCL
  let T : C3→ₗ[ℝ]CL := {
    toFun := fun A=>(A.comp L).smulRight (eAxis i)
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro x
      change ((A+B) (L x)) • eAxis i=A (L x) • eAxis i+B (L x) • eAxis i
      rw [_root_.add_apply,add_smul]
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext
      intro x
      change (c*A (L x)) • eAxis i=c • (A (L x) • eAxis i)
      rw [mul_smul] }
  apply T.mkContinuous (‖L‖*‖eAxis i‖)
  intro A
  change ‖(A.comp L).smulRight (eAxis i)‖≤‖L‖*‖eAxis i‖*‖A‖
  apply ((A.comp L).smulRight (eAxis i)).opNorm_le_bound (by positivity)
  intro w
  change ‖A (L w) • eAxis i‖≤_
  rw [norm_smul]
  calc
    _≤(‖A‖*‖L w‖)*‖eAxis i‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _≤(‖A‖*(‖L‖*‖w‖))*‖eAxis i‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg _)) (norm_nonneg _)
    _=_ := by ring

theorem norm_actual_lift_spatial_covector_norm (i:Ix4) :
    ‖normActualLiftSpatialCovector i‖≤‖normOriginalRestDensitySpatialCL‖*‖eAxis i‖ := by
  unfold normActualLiftSpatialCovector
  apply LinearMap.mkContinuous_norm_le
  positivity

theorem norm_actual_whole_displacement_is_smooth_two
    (u:Ix4→SpaceModel→ℝ) (H:∀i,ContDiff ℝ 2 (u i)) :
    ContDiff ℝ 2 (normActualRestWholeHarmonicDisplacement u) := by
  unfold normActualRestWholeHarmonicDisplacement
  exact ContDiff.sum (fun i _=>(H i).comp normOriginalRestDensitySpatialCL.contDiff |>.smul contDiff_const)

theorem norm_actual_whole_displacement_reads_spatial_hessian
    (u:Ix4→SpaceModel→ℝ) (H:∀i,ContDiff ℝ 2 (u i)) (z:X) :
    let L:=normOriginalRestDensitySpatialCL
    fderiv ℝ (fderiv ℝ (normActualRestWholeHarmonicDisplacement u)) z =
      ∑i:Ix4,(normActualLiftSpatialCovector i).comp
        ((fderiv ℝ (fderiv ℝ (u i)) (L z)).comp L) := by
  intro L
  let D (i:Ix4) (x:X) : CL := normActualLiftSpatialCovector i (fderiv ℝ (u i) (L x))
  let A (i:Ix4) : X→L[ℝ]CL := (normActualLiftSpatialCovector i).comp
    ((fderiv ℝ (fderiv ℝ (u i)) (L z)).comp L)
  have E (x:X) (i:Ix4) : HasFDerivAt (fun y=>u i (L y) • eAxis i) (D i x) x := by
    exact (((H i).differentiable (by decide) (L x)).hasFDerivAt.comp x L.hasFDerivAt).smul_const (eAxis i)
  have F (x:X) : fderiv ℝ (normActualRestWholeHarmonicDisplacement u) x=∑i:Ix4,D i x := by
    have T (s:Finset Ix4) : HasFDerivAt (fun y=>∑ i∈s,u i (L y) • eAxis i) (∑ i∈s,D i x) x := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact hasFDerivAt_const _ _
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        apply ((E x i).add ih).congr_of_eventuallyEq
        filter_upwards [] with t
        rw [Finset.sum_insert hi]
        rfl
    exact (T Finset.univ).fderiv
  have d (i:Ix4) : HasFDerivAt (D i) (A i) z := by
    have h : DifferentiableAt ℝ (fderiv ℝ (u i)) (L z) :=
      ((H i).fderiv_right (m:=1) (by decide)).differentiable (by decide) _
    exact (normActualLiftSpatialCovector i).hasFDerivAt.comp z (h.hasFDerivAt.comp z L.hasFDerivAt)
  have T (s:Finset Ix4) : HasFDerivAt (fun y=>∑ i∈s,D i y) (∑ i∈s,A i) z := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasFDerivAt_const _ _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply ((d i).add ih).congr_of_eventuallyEq
      filter_upwards [] with t
      rw [Finset.sum_insert hi]
      rfl
  exact ((T Finset.univ).congr_of_eventuallyEq (Filter.Eventually.of_forall F)).fderiv

theorem norm_actual_whole_displacement_second_derivative_decay
    (u:Ix4→SpaceModel→ℝ) (H:∀i,ContDiff ℝ 2 (u i)) (z:X) (b C:ℝ) (C0:0≤C)
    (B:∀i:Ix4,∀j k:Ix3,|graphDir (endUnitAxis j) (graphDir (endUnitAxis k) (u i))
      (normOriginalRestDensitySpatialCL z)|≤C*normHarmonicRadius (normOriginalRestDensitySpatialCL z)^(-b)) :
    ‖fderiv ℝ (fderiv ℝ (normActualRestWholeHarmonicDisplacement u)) z‖≤
      (C*normActualWholeShearHessianBudget)*normHarmonicRadius (normOriginalRestDensitySpatialCL z)^(-b) := by
  let L:=normOriginalRestDensitySpatialCL
  let S:=∑j:Ix3,‖normActualEuclideanAxisProjection j‖
  let ρ:=normHarmonicRadius (L z)^(-b)
  let Q (i:Ix4):=fderiv ℝ (fderiv ℝ (u i)) (L z)
  have ρ0 : 0≤ρ := Real.rpow_nonneg (norm_harmonic_radius_positive (L z)).le _
  have Hq (i:Ix4) : ‖Q i‖≤(C*ρ)*S^2 :=
    norm_actual_spatial_hessian_norm_from_true_second_axes (u i) (L z)
      (((H i).fderiv_right (m:=1) (by decide)).differentiable (by decide) _)
      (C*ρ) (mul_nonneg C0 ρ0) (B i)
  rw [norm_actual_whole_displacement_reads_spatial_hessian u H z]
  change ‖∑ i:Ix4,(normActualLiftSpatialCovector i).comp ((Q i).comp L)‖≤_
  refine (norm_sum_le Finset.univ (fun i:Ix4=>(normActualLiftSpatialCovector i).comp ((Q i).comp L))).trans ?_
  have H1 (i:Ix4) : ‖(normActualLiftSpatialCovector i).comp ((Q i).comp L)‖ ≤
      ((C*ρ)*S^2*‖L‖^2)*‖eAxis i‖ := by
    have q₁ := (ContinuousLinearMap.opNorm_comp_le (Q i) L).trans
      (mul_le_mul_of_nonneg_right (Hq i) (norm_nonneg _))
    calc
      _≤‖normActualLiftSpatialCovector i‖*‖(Q i).comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤(‖L‖*‖eAxis i‖)*((C*ρ)*S^2*‖L‖) := mul_le_mul
        (norm_actual_lift_spatial_covector_norm i) q₁ (norm_nonneg ((Q i).comp L)) (by positivity)
      _=_ := by ring
  refine (Finset.sum_le_sum (fun i _=>H1 i)).trans_eq ?_
  rw [←Finset.mul_sum]
  unfold normActualWholeShearHessianBudget S L ρ
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_lift_spatial_covector_norm
#print axioms EMClassification.norm_actual_whole_displacement_is_smooth_two
#print axioms EMClassification.norm_actual_whole_displacement_reads_spatial_hessian
#print axioms EMClassification.norm_actual_whole_displacement_second_derivative_decay

