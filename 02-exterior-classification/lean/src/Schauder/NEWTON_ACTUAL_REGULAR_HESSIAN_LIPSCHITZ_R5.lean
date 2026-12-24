import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_HESSIAN_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_LIPSCHITZ_R2

/-! For t>0 the true Newton regular gradient is globally
Lipschitz. The size depends on t as expected, while the off-pole
size is dominated uniformly by a genuine r^-3 kernel. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewtonRegular_hessian_global (t : ℝ) (ht : 0<t) (x : SpaceModel) (i j : Ix3) :
    |graphNewtonRegularHessian t x i j|≤4*graphNewtonScale*t^(-(3/2):ℝ) := by
  let R := graphNewtonQ x
  let Q := R+t
  have r0 : 0≤R := actualNewtonQ_nonnegative x
  have h0 : 0<Q := add_pos_of_nonneg_of_pos r0 ht
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hle : t≤Q := le_add_of_nonneg_left r0
  have hi : Q^(-(3/2):ℝ)≤t^(-(3/2):ℝ) :=
    Real.rpow_le_rpow_of_nonpos ht hle (by norm_num)
  have hε : |(if i=j then (1:ℝ) else 0)|≤1 := by split <;> norm_num
  have hX : |x i| * |x j|≤Q := by
    have O := mul_le_mul (actualNewton_coordinate_abs_le_norm x i) (actualNewton_coordinate_abs_le_norm x j)
      (abs_nonneg _) (norm_nonneg _)
    exact O.trans (show ‖x‖*‖x‖≤Q by
      rw [←pow_two,←graphNewtonQ_norm]; exact le_add_of_nonneg_right ht.le)
  have hM : Q*Q^(-(5/2):ℝ)=Q^(-(3/2):ℝ) := by
    calc
      _ = Q^(1:ℝ)*Q^(-(5/2):ℝ) := by rw [Real.rpow_one]
      _ = Q^((1:ℝ)+(-(5/2):ℝ)) := (Real.rpow_add h0 _ _).symm
      _ = _ := by norm_num
  change |graphNewtonScale*(Q^(-(3/2):ℝ)*(if i=j then 1 else 0)-3*Q^(-(5/2):ℝ)*x i*x j)|≤_
  rw [abs_mul,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hc).trans ?_
  simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg h0.le _),abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  have h₁ := mul_le_mul_of_nonneg_left hε (Real.rpow_nonneg h0.le (-(3/2):ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hX (by positivity : 0≤3*Q^(-(5/2):ℝ))
  rw [mul_one] at h₁
  have eq : 3*Q^(-(5/2):ℝ)*Q=3*Q^(-(3/2):ℝ) := by rw [mul_assoc,mul_comm (Q^(-(5/2):ℝ)) Q,hM]
  rw [eq] at h₂
  have h := add_le_add h₁ h₂
  rw [←mul_assoc] at h
  have g := mul_le_mul_of_nonneg_left (add_le_add hi (mul_le_mul_of_nonneg_left hi
    (by norm_num : (0:ℝ)≤3))) hc
  exact (mul_le_mul_of_nonneg_left h hc).trans (g.trans_eq (show graphNewtonScale*(t^(-(3/2):ℝ)+3*t^(-(3/2):ℝ))=
    4*graphNewtonScale*t^(-(3/2):ℝ) by ring))

theorem actualNewtonRegular_gradient_differentiable
    (t : ℝ) (ht : 0<t) (x : SpaceModel) (i : Ix3) :
    DifferentiableAt ℝ (fun y=>graphNewtonRegularGradient t y i) x := by
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  exact (((actualNewtonRegular_q_rpow t ht x (-(3/2):ℝ)).const_mul graphNewtonScale).mul
    P.hasFDerivAt).differentiableAt

theorem actualNewtonRegular_gradient_lipschitz
    (t : ℝ) (ht : 0<t) (i : Ix3) :
    LipschitzWith (Real.toNNReal (12*graphNewtonScale*t^(-(3/2):ℝ)))
      (fun y=>graphNewtonRegularGradient t y i) := by
  let C := 4*graphNewtonScale*t^(-(3/2):ℝ)
  have hC : 0≤C := by unfold C graphNewtonScale; positivity
  refine lipschitzWith_of_nnnorm_fderiv_le (fun x=>actualNewtonRegular_gradient_differentiable t ht x i) ?_
  intro x
  have Q : ‖fderiv ℝ (fun y=>graphNewtonRegularGradient t y i) x‖≤3*C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    let L := fderiv ℝ (fun y=>graphNewtonRegularGradient t y i) x
    have hX : (∑ j : Ix3,u j • endUnitAxis j)=u := by
      apply PiLp.ext
      intro q
      have hA (j : Ix3) : endUnitAxis j q=(if j=q then 1 else 0) := rfl
      simp [hA,mul_ite]
    change ‖L u‖≤3*C*‖u‖
    conv_lhs => rw [←hX,map_sum,Real.norm_eq_abs]
    simp only [map_smul,smul_eq_mul]
    calc
      _≤∑ j : Ix3,|u j*L (endUnitAxis j)| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _j : Ix3,‖u‖*C := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have H : |L (endUnitAxis j)|≤C := by
          change |fderiv ℝ (fun y=>graphNewtonRegularGradient t y i) x (endUnitAxis j)|≤C
          rw [actualNewtonRegular_hessian_slots t ht x i j]
          exact actualNewtonRegular_hessian_global t ht x i j
        exact mul_le_mul (actualNewton_coordinate_abs_le_norm u j) H (abs_nonneg _) (norm_nonneg _)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have hC0 : 0≤12*graphNewtonScale*t^(-(3/2):ℝ) := by unfold graphNewtonScale; positivity
  have q := Q.trans_eq (show 3*C=12*graphNewtonScale*t^(-(3/2):ℝ) by dsimp [C]; ring)
  rw [←Real.coe_toNNReal _ hC0] at q
  exact_mod_cast q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewtonRegular_hessian_global
#print axioms EMClassification.Tod4.actualNewtonRegular_gradient_lipschitz