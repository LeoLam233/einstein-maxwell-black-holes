import integration_tod3.RestNewtonActualRadialMoments
import integration_tod3.RestNewtonActualCutCommutator
import integration_tod3.RestNewtonActualGradientMoments
import TOD4_SCHAUDER_NEWTON_ACTUAL_LAPLACE_EXACT_RIGHT_INVERSE_R2

/-! The decaying field itself and its genuine first derivative
are read by the same noncompact Newton integrals. The sole limiting
step is the exact compact identity with the true cutoff commutator;
no extra harmonic remainder or uniqueness premise is introduced. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators ENNReal Convolution
noncomputable section
set_option autoImplicit false

theorem actual_rest_true_Laplacian_smooth_compact
    (W : SpaceModel→ℝ) (hw : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) :
    ContDiff ℝ ∞ (graphCoreLaplacian W) ∧ HasCompactSupport (graphCoreLaplacian W) := by
  unfold graphCoreLaplacian
  simp only [Fin.sum_univ_three]
  exact ⟨((graphCoreHessian_smooth W hw 0 0).add (graphCoreHessian_smooth W hw 1 1)).add
      (graphCoreHessian_smooth W hw 2 2),
    ((graphCoreHessian_compact W hc 0 0).add (graphCoreHessian_compact W hc 1 1)).add
      (graphCoreHessian_compact W hc 2 2)⟩

theorem actual_rest_reflect_integral_kernel
    (k f : SpaceModel→ℝ) (x : SpaceModel) :
    (∫ y,k y*f (x-y))=(∫ y,k (x-y)*f y) := by
  let A := graphNewtonReflectAt x
  have e : MeasurableEmbedding A :=
    (graphNewtonReflectAt_isometry x).isClosedEmbedding.measurableEmbedding
  have H := (actualNewton_reflect_preserves_volume x).integral_comp e (fun y=>k y*f (x-y))
  change (∫ y,k (x-y)*f (x-(x-y)))=(∫ y,k y*f (x-y)) at H
  simpa only [sub_sub_cancel] using H.symm

set_option maxHeartbeats 950000 in
theorem actual_rest_cut_kernel_same_field
    (W k : SpaceModel→ℝ) (x : SpaceModel) (b C m A : ℝ) (bd : 0<b) (C0 : 0≤C) (m1 : 1≤m) (A0 : 0≤A)
    (hw : ContDiff ℝ ∞ W) (km : Measurable k)
    (hW : ∀y,1≤‖y‖→ |W y|≤C*‖y‖^(-b))
    (hD : ∀y,1≤‖y‖→∀i : Ix3,|graphDir (endUnitAxis i) W y|≤C*‖y‖^(-b-1))
    (hK : ∀ z,|k z|≤A*‖z‖^(-m))
    (hI : Integrable (fun y=>k (x-y)*graphCoreLaplacian W y) volume)
    (X : ℝ)
    (exactCut : ∀R>‖x‖,(∫ y,k (x-y)*graphCoreLaplacian
      (fun z=>actualNewtonEnergyScaledCut R z*W z) y)=X) :
    (∫ y,k (x-y)*graphCoreLaplacian W y)=X := by
  obtain ⟨B,B0,HB⟩ := actual_rest_cut_commutator_same_field_power W b C bd C0 hW hD
  let R (n : ℕ) : ℝ := 2*‖x‖+1+(n:ℝ)
  let V (n : ℕ) := fun z=>actualNewtonEnergyScaledCut (R n) z*W z
  let g := fun y=>k (x-y)*graphCoreLaplacian W y
  let F (n : ℕ) := fun y=>k (x-y)*graphCoreLaplacian (V n) y
  let q := -m-b-2
  let D := A*B/((2:ℝ)^(-m)*(2:ℝ)^(-b-2))
  let S := fun y : SpaceModel=>actualRestRadialTail (1/2) q ‖y‖
  let M := fun y=>|g y|+D*S y
  have R1 (n : ℕ) : 1≤R n := by dsimp [R]; linarith only [norm_nonneg x,Nat.cast_nonneg (α:=ℝ) n]
  have RX (n : ℕ) : 2*‖x‖<R n := by dsimp [R]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have rx (n : ℕ) : ‖x‖<R n := by linarith only [RX n,norm_nonneg x]
  have rP (n : ℕ) : 0<R n := zero_lt_one.trans_le (R1 n)
  have P (n : ℕ) : ContDiff ℝ ∞ (V n) ∧ HasCompactSupport (V n) := by
    have E := actualNewton_energy_scaled_cut_smooth_and_compact (rP n)
    exact ⟨E.1.mul hw,E.2.mul_right⟩
  have Mf : Integrable M volume := hI.abs.add
    (((actual_rest_true_radial_power_tail_integrable (1/2) q (by norm_num)
      (by dsimp [q]; linarith only [m1,bd])).1).const_mul _)
  have D0 : 0≤D := by dsimp [D]; positivity
  have S0 (y : SpaceModel) : 0≤S y := indicator_nonneg
    (fun _ _=>Real.rpow_nonneg (norm_nonneg y) _) ‖y‖
  have Kmeas : Measurable (fun y=>k (x-y)) := km.comp (measurable_const.sub measurable_id)
  have FA (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (Kmeas.mul (actual_rest_true_Laplacian_smooth_compact (V n) (P n).1 (P n).2).1.continuous.measurable).aestronglyMeasurable
  have ER (n : ℕ) (y : SpaceModel) :
      |k (x-y)*actualRestCutCommutator W (R n) y|≤D*S y := by
    by_cases h : ‖y‖<R n ∨ 2*R n<‖y‖
    · rw [actual_rest_cut_commutator_zero W (R n) (rP n) y h,mul_zero,abs_zero]
      exact mul_nonneg D0 (S0 y)
    · have L : R n≤‖y‖ := le_of_not_gt (fun e=>h (Or.inl e))
      have U : ‖y‖≤2*R n := le_of_not_gt (fun e=>h (Or.inr e))
      have Y : 0<‖y‖ := (rP n).trans_le L
      have hs : (1/2:ℝ)<‖y‖ := by linarith only [R1 n,L]
      have es : S y=‖y‖^q := indicator_of_mem hs _
      have K : ‖y‖/2≤‖x-y‖ := by
        have hT := norm_add_le x (y-x)
        rw [add_comm x (y-x),sub_add_cancel,norm_sub_rev y x] at hT
        linarith only [RX n,L,hT]
      have N := Real.rpow_le_rpow_of_nonpos (half_pos Y) K (by linarith only [m1] : -m≤0)
      have E := Real.rpow_le_rpow_of_nonpos (half_pos Y)
        (by linarith only [U] : ‖y‖/2≤R n) (by linarith only [bd] : -b-2≤0)
      rw [abs_mul,es]
      calc
        _≤(A*‖x-y‖^(-m))*(B*(R n)^(-b-2)) :=
          mul_le_mul (hK _) (HB _ (R1 n) y) (abs_nonneg _) (by positivity)
        _≤(A*(‖y‖/2)^(-m))*(B*(‖y‖/2)^(-b-2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left N A0) (mul_le_mul_of_nonneg_left E B0)
            (by positivity) (by positivity)
        _=D*‖y‖^q := by
          rw [Real.div_rpow Y.le (by norm_num : (0:ℝ)≤2),
            Real.div_rpow Y.le (by norm_num : (0:ℝ)≤2)]
          unfold D
          calc
            _=(A*B/((2:ℝ)^(-m)*(2:ℝ)^(-b-2)))*(‖y‖^(-m)*‖y‖^(-b-2)) := by ring
            _=_ := by
              rw [←Real.rpow_add Y,show (-m)+(-b-2)=q by unfold q; ring]
  have mBound (n : ℕ) (y : SpaceModel) : ‖F n y‖≤M y := by
    change |k (x-y)*graphCoreLaplacian (V n) y|≤_
    rw [show graphCoreLaplacian (V n) y=actualNewtonEnergyScaledCut (R n) y*graphCoreLaplacian W y+
          actualRestCutCommutator W (R n) y from actual_rest_cut_product_Laplacian W hw _ (rP n) y,mul_add]
    refine (abs_add_le ..).trans (add_le_add ?_ (ER n y))
    rw [show k (x-y)*(actualNewtonEnergyScaledCut (R n) y*graphCoreLaplacian W y)
        =actualNewtonEnergyScaledCut (R n) y*g y by dsimp [g]; ring, abs_mul,
      abs_of_nonneg (actual_rest_cut_size_global (R n) y).1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (actual_rest_cut_size_global (R n) y).2 (abs_nonneg (g y))
  have pt (y : SpaceModel) : Tendsto (fun n=>F n y) atTop (𝓝 (g y)) := by
    have P : (fun n=>F n y)=ᶠ[atTop] (fun _ : ℕ=>g y) := by
      obtain ⟨N,HN⟩ := exists_nat_gt ‖y‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have f : ‖y‖<R n := by
        have h := (Nat.cast_le (α:=ℝ)).2 hn
        dsimp [R]
        linarith only [h,HN,norm_nonneg x]
      have e := (actualNewton_energy_cut_germ_one (R n) (rP n) y f).eq_of_nhds
      change k (x-y)*graphCoreLaplacian (V n) y=g y
      rw [show graphCoreLaplacian (V n) y=actualNewtonEnergyScaledCut (R n) y*graphCoreLaplacian W y+
          actualRestCutCommutator W (R n) y from actual_rest_cut_product_Laplacian W hw _ (rP n) y,
        e,actual_rest_cut_commutator_zero W (R n) (rP n) y (Or.inl f),add_zero,one_mul]
    exact tendsto_const_nhds.congr' P.symm
  have H := tendsto_integral_of_dominated_convergence M FA Mf
    (fun n=>Eventually.of_forall (mBound n)) (Eventually.of_forall pt)
  have const : (fun n=>∫ y,F n y)=(fun _ : ℕ=>X) := funext (fun n=>exactCut (R n) (rx n))
  rw [const] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

theorem actual_rest_potential_from_same_Laplacian
    (W : SpaceModel→ℝ) (x : SpaceModel) (b C : ℝ) (bd : 0<b) (C0 : 0≤C)
    (hw : ContDiff ℝ ∞ W)
    (hW : ∀y,1≤‖y‖→ |W y|≤C*‖y‖^(-b))
    (hD : ∀y,1≤‖y‖→∀i : Ix3,|graphDir (endUnitAxis i) W y|≤C*‖y‖^(-b-1))
    (hI : Integrable (fun y=>graphNewtonPotential (x-y)*graphCoreLaplacian W y) volume) :
    (∫ y,graphNewtonPotential (x-y)*graphCoreLaplacian W y)=W x := by
  have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have km : Measurable graphNewtonPotential := by
    rw [funext actualNewton_potential_length]
    exact measurable_const.mul measurable_norm.inv
  have ka (z : SpaceModel) : |graphNewtonPotential z|≤graphNewtonScale*‖z‖^(-1:ℝ) := by
    rw [actualNewton_potential_length,abs_mul,abs_neg,abs_of_nonneg a,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),Real.rpow_neg_one]
  refine actual_rest_cut_kernel_same_field W _ x b C 1 graphNewtonScale bd C0 le_rfl a hw km hW hD ka hI _ ?_
  intro R RX
  let U := fun z=>actualNewtonEnergyScaledCut R z*W z
  have R0 := (norm_nonneg x).trans_lt RX
  have E := actualNewton_energy_scaled_cut_smooth_and_compact R0
  have hU : ContDiff ℝ ∞ U := E.1.mul hw
  have cU : HasCompactSupport U := E.2.mul_right
  have D := congrFun (actualNewton_convolution_actual_Laplace_test U hU cU) x
  change (∫ y,graphNewtonPotential y*graphCoreLaplacian U (x-y))=U x at D
  rw [actual_rest_reflect_integral_kernel] at D
  have hEq := (actualNewton_energy_cut_germ_one R R0 x RX).eq_of_nhds
  change actualNewtonEnergyScaledCut R x=1 at hEq
  simpa only [U,hEq,one_mul] using D

theorem actual_rest_gradient_from_same_Laplacian
    (W : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) (b C : ℝ) (bd : 0<b) (C0 : 0≤C)
    (hw : ContDiff ℝ ∞ W)
    (hW : ∀y,1≤‖y‖→ |W y|≤C*‖y‖^(-b))
    (hD : ∀y,1≤‖y‖→∀j : Ix3,|graphDir (endUnitAxis j) W y|≤C*‖y‖^(-b-1))
    (hI : Integrable (fun y=>graphNewtonGradient (x-y) i*graphCoreLaplacian W y) volume) :
    (∫ y,graphNewtonGradient (x-y) i*graphCoreLaplacian W y)=graphDir (endUnitAxis i) W x := by
  have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have km : Measurable (fun z=>graphNewtonGradient z i) := by
    let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    rw [funext (fun z=>actual_rest_Newton_gradient_exact_norm_slots z i)]
    exact (measurable_const.mul (measurable_norm.pow_const _)).mul P.continuous.measurable
  refine actual_rest_cut_kernel_same_field W _ x b C 2 graphNewtonScale bd C0 (by norm_num) a hw km hW hD
    (fun y=>actual_rest_Newton_gradient_size y i) hI _ ?_
  intro R RX
  let U := fun z=>actualNewtonEnergyScaledCut R z*W z
  have R0 := (norm_nonneg x).trans_lt RX
  have E := actualNewton_energy_scaled_cut_smooth_and_compact R0
  have hU : ContDiff ℝ ∞ U := E.1.mul hw
  have cU : HasCompactSupport U := E.2.mul_right
  have c := actual_rest_true_Laplacian_smooth_compact U hU cU
  have D := actualNewton_convolution_first_same_source (graphCoreLaplacian U) c.1 c.2 x i
  rw [actualNewton_convolution_actual_Laplace_test U hU cU,actual_rest_reflect_integral_kernel] at D
  have ZZ : U=ᶠ[𝓝 x] W := (actualNewton_energy_cut_germ_one R R0 x RX).mono (fun z e=>by dsimp [U]; rw [e,one_mul])
  unfold graphDir at D ⊢
  rw [ZZ.fderiv_eq] at D
  exact D.symm

#print axioms actual_rest_cut_kernel_same_field
#print axioms actual_rest_potential_from_same_Laplacian
#print axioms actual_rest_gradient_from_same_Laplacian
end
end EMClassification.Tod3.RestNewton
