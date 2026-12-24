import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_FULL_ENERGY_R5
import integration_tod3.RestNewtonActualNearCriticalMoment

/-! On the original Euclidean chart, the exact compact identity
N*Δ(χ_R W)=χ_R W pays only one derivative of W in its annulus.
This is the actual commutator needed to recover the same W without
asserting separate entire-harmonic or global convolution regularity. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false

def actualRestCutCommutator (W : SpaceModel→ℝ) (R : ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,(W x*graphCoreHessian (actualNewtonEnergyScaledCut R) x i i+
    2*graphDir (endUnitAxis i) (actualNewtonEnergyScaledCut R) x*graphDir (endUnitAxis i) W x)

theorem actual_rest_cut_product_Laplacian (W : SpaceModel→ℝ) (hw : ContDiff ℝ ∞ W)
    (R : ℝ) (R0 : 0<R) (x : SpaceModel) :
    graphCoreLaplacian (fun y=>actualNewtonEnergyScaledCut R y*W y) x=
      actualNewtonEnergyScaledCut R x*graphCoreLaplacian W x+actualRestCutCommutator W R x := by
  unfold graphCoreLaplacian actualRestCutCommutator
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  rw [actualNewton_energy_real_product_Hessian _ _ (actualNewton_energy_scaled_cut_smooth_and_compact R0).1 hw]
  ring

theorem actual_rest_cut_commutator_zero (W : SpaceModel→ℝ) (R : ℝ)
    (R0 : 0<R) (x : SpaceModel) (inside : ‖x‖<R ∨ 2*R<‖x‖) :
    actualRestCutCommutator W R x=0 := by
  unfold actualRestCutCommutator
  refine Finset.sum_eq_zero (fun i _=>?_ )
  obtain ⟨h1,h2⟩ := actualNewton_energy_cut_local_const_derivatives R R0 x inside i i
  rw [h1,h2]
  ring

theorem actual_rest_cut_commutator_compact_smooth (W : SpaceModel→ℝ)
    (hw : ContDiff ℝ ∞ W) (R : ℝ) (R0 : 0<R) :
    ContDiff ℝ ∞ (actualRestCutCommutator W R) ∧ HasCompactSupport (actualRestCutCommutator W R) := by
  have χ := (actualNewton_energy_scaled_cut_smooth_and_compact R0).1
  constructor
  · let F (i : Ix3) := fun x=>W x*graphCoreHessian (actualNewtonEnergyScaledCut R) x i i+
        2*graphDir (endUnitAxis i) (actualNewtonEnergyScaledCut R) x*graphDir (endUnitAxis i) W x
    have hF (i : Ix3) : ContDiff ℝ ∞ (F i) :=
      (hw.mul (graphCoreHessian_smooth _ χ i i)).add
        ((contDiff_const.mul (graphDir_smooth _ _ χ)).mul (graphDir_smooth _ _ hw))
    change ContDiff ℝ ∞ (fun x=>∑ i : Ix3,F i x)
    simp only [Fin.sum_univ_three]
    exact ((hF 0).add (hF 1)).add (hF 2)
  · apply (isCompact_closedBall (0:SpaceModel) (2*R)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra k
    have h : 2*R<‖x‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using k
    exact hx (actual_rest_cut_commutator_zero W R R0 x (Or.inr h))

theorem actual_rest_cut_size_global (R : ℝ) (x : SpaceModel) :
    0≤actualNewtonEnergyScaledCut R x ∧ actualNewtonEnergyScaledCut R x≤1 :=
  actualNewton_energy_fixed_cut.2.2.2.1 _

set_option maxHeartbeats 750000 in
theorem actual_rest_cut_commutator_same_field_power
    (W : SpaceModel→ℝ) (b C : ℝ) (b0 : 0<b) (C0 : 0≤C)
    (hw : ∀ x,1≤‖x‖→ |W x|≤C*‖x‖^(-b))
    (hd : ∀ x,1≤‖x‖→∀i : Ix3,|graphDir (endUnitAxis i) W x|≤C*‖x‖^(-b-1)) :
    ∃ B≥0,∀ R≥1,∀ x,|actualRestCutCommutator W R x|≤B*R^(-b-2) := by
  obtain ⟨D,D0,H⟩ := actualNewton_fixed_cut_two_jets_bounded
  refine ⟨9*D*C,by positivity,?_⟩
  intro R hR x
  have R0 : 0<R := zero_lt_one.trans_le hR
  by_cases h : ‖x‖<R ∨ 2*R<‖x‖
  · rw [actual_rest_cut_commutator_zero W R R0 x h,abs_zero]
    positivity
  have Z : R≤‖x‖ := le_of_not_gt (fun hh=>h (Or.inl hh))
  have Z0 : 1≤‖x‖ := hR.trans Z
  have w : |W x|≤C*R^(-b) := (hw x Z0).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos R0 Z (neg_nonpos.mpr b0.le)) C0)
  have dw (i : Ix3) : |graphDir (endUnitAxis i) W x|≤C*R^(-b-1) := (hd x Z0 i).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos R0 Z (by linarith only [b0])) C0)
  have dχ (i : Ix3) : |graphDir (endUnitAxis i) (actualNewtonEnergyScaledCut R) x|≤D*R^(-1:ℝ) := by
    rw [(actualNewton_energy_scaled_cut_derivatives R x i i).1,abs_mul,abs_of_nonneg (inv_nonneg.mpr R0.le),
      Real.rpow_neg_one,mul_comm D]
    exact mul_le_mul_of_nonneg_left ((H (R⁻¹ • x)).1 i) (inv_nonneg.mpr R0.le)
  have ddχ (i : Ix3) : |graphCoreHessian (actualNewtonEnergyScaledCut R) x i i|≤D*R^(-2:ℝ) := by
    rw [(actualNewton_energy_scaled_cut_derivatives R x i i).2,abs_mul,abs_of_nonneg (sq_nonneg _),
      show (R⁻¹)^2=R^(-2:ℝ) by
        rw [inv_pow,show (-2:ℝ)= -(↑(2:ℕ):ℝ) by norm_num,Real.rpow_neg R0.le,Real.rpow_natCast],
      mul_comm D]
    exact mul_le_mul_of_nonneg_left ((H (R⁻¹ • x)).2 i i) (Real.rpow_nonneg R0.le _)
  have P (i : Ix3) : |W x*graphCoreHessian (actualNewtonEnergyScaledCut R) x i i|≤D*C*R^(-b-2) := by
    rw [abs_mul]
    calc
      _≤(C*R^(-b))*(D*R^(-2:ℝ)) := mul_le_mul w (ddχ i) (abs_nonneg _) (by positivity)
      _=(D*C)*(R^(-b)*R^(-2:ℝ)) := by ring
      _=_ := by rw [←Real.rpow_add R0,show (-b)+(-2:ℝ)=-b-2 by ring]
  have Q (i : Ix3) : |2*graphDir (endUnitAxis i) (actualNewtonEnergyScaledCut R) x*
      graphDir (endUnitAxis i) W x|≤2*D*C*R^(-b-2) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    calc
      _≤(2*(D*R^(-1:ℝ)))*(C*R^(-b-1)) := mul_le_mul
        (mul_le_mul_of_nonneg_left (dχ i) (by norm_num)) (dw i) (abs_nonneg _) (by positivity)
      _=(2*D*C)*(R^(-1:ℝ)*R^(-b-1)) := by ring
      _=_ := by rw [←Real.rpow_add R0,show (-1:ℝ)+(-b-1)=-b-2 by ring]
  let f (i : Ix3) := W x*graphCoreHessian (actualNewtonEnergyScaledCut R) x i i+
    2*graphDir (endUnitAxis i) (actualNewtonEnergyScaledCut R) x*graphDir (endUnitAxis i) W x
  have fB (i : Ix3) : |f i|≤3*D*C*R^(-b-2) := by
    unfold f
    exact ((abs_add_le ..).trans (add_le_add (P i) (Q i))).trans_eq (by ring)
  change |∑ i : Ix3,f i|≤_
  calc
    _≤∑ i : Ix3,|f i| := by simpa only [Real.norm_eq_abs] using norm_sum_le (s:=Finset.univ) f
    _≤∑ _i : Ix3,3*D*C*R^(-b-2) := Finset.sum_le_sum (fun i _=>fB i)
    _=_ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      change (3:ℝ)*(3*D*C*R^(-b-2))=_
      ring

#print axioms actual_rest_cut_product_Laplacian
#print axioms actual_rest_cut_commutator_compact_smooth
#print axioms actual_rest_cut_commutator_same_field_power
end
end EMClassification.Tod3.RestNewton
