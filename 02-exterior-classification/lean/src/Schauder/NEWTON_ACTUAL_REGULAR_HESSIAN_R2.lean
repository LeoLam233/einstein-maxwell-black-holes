import TOD4_SCHAUDER_NEWTON_ACTUAL_REGULAR_KERNEL
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DERIVATIVE_R4

/-! All slots of the smooth regularized Hessian. Its trace is
the positive actual Newton approximate point mass, not a
postulated delta coefficient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

def graphNewtonRegularHessian (t : ℝ) (x : SpaceModel) (i j : Ix3) : ℝ :=
  graphNewtonScale*((graphNewtonQ x+t)^(-(3/2):ℝ)*(if i=j then 1 else 0)-
    3*(graphNewtonQ x+t)^(-(5/2):ℝ)*x i*x j)

theorem actualNewtonRegular_q_rpow (t : ℝ) (ht : 0<t) (x : SpaceModel) (p : ℝ) :
    HasFDerivAt (fun y=>(graphNewtonQ y+t)^p)
      ((p*(graphNewtonQ x+t)^(p-1)) • fderiv ℝ graphNewtonQ x) x := by
  have q0 : 0<graphNewtonQ x+t := add_pos_of_nonneg_of_pos (actualNewtonQ_nonnegative x) ht
  have hQ : DifferentiableAt ℝ graphNewtonQ x := by
    unfold graphNewtonQ
    apply DifferentiableAt.fun_sum
    intro i _
    exact (PiLp.proj 2 (fun _ : Ix3=>ℝ) i).differentiableAt.pow 2
  have h := Real.hasDerivAt_rpow_const (p:=p) (x:=graphNewtonQ x+t) (Or.inl q0.ne')
  exact h.comp_hasFDerivAt x (hQ.hasFDerivAt.add_const t)

theorem actualNewtonRegular_hessian_slots (t : ℝ) (ht : 0<t) (x : SpaceModel) (i j : Ix3) :
    fderiv ℝ (fun y=>graphNewtonRegularGradient t y i) x (endUnitAxis j)=
      graphNewtonRegularHessian t x i j := by
  let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have H := congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis j))
    (((actualNewtonRegular_q_rpow t ht x (-(3/2):ℝ)).const_mul graphNewtonScale).mul L.hasFDerivAt).fderiv
  have ha (k : Ix3) : endUnitAxis j k=(if j=k then 1 else 0) := rfl
  have hsum : (∑ k : Ix3,x k*endUnitAxis j k)=x j := by simp [ha,mul_ite]
  have he : L (endUnitAxis j)=(if i=j then (1:ℝ) else 0) := by
    change (if j=i then (1:ℝ) else 0)=_
    by_cases h : i=j <;> simp [h,eq_comm]
  change fderiv ℝ (fun y=>graphNewtonRegularGradient t y i) x (endUnitAxis j)=_ at H
  rw [H]
  simp only [add_apply,smul_apply,smul_eq_mul,actualGraphNewtonQ_first,hsum,he]
  rw [show (-(3/2):ℝ)-1= -(5/2) by norm_num]
  change _ = graphNewtonScale*((graphNewtonQ x+t)^(-(3/2):ℝ)*(if i=j then 1 else 0)-
    3*(graphNewtonQ x+t)^(-(5/2):ℝ)*x i*x j)
  have hL : L x=x i := rfl
  rw [hL]
  ring

theorem actualNewtonRegular_trace (t : ℝ) (ht : 0<t) (x : SpaceModel) :
    (∑ i : Ix3,graphNewtonRegularHessian t x i i)=
      3*graphNewtonScale*t*(graphNewtonQ x+t)^(-(5/2):ℝ) := by
  let Q := graphNewtonQ x+t
  have q0 : 0<Q := add_pos_of_nonneg_of_pos (actualNewtonQ_nonnegative x) ht
  have hPow : Q^(-(3/2):ℝ)=Q*Q^(-(5/2):ℝ) := by
    calc
      _ = Q^((1:ℝ)+(-(5/2):ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add q0,Real.rpow_one]
  unfold graphNewtonRegularHessian
  simp only [ite_true,mul_one,←Finset.mul_sum,Finset.sum_sub_distrib]
  change graphNewtonScale*((∑ _i : Ix3,Q^(-(3/2):ℝ))-∑ i : Ix3,3*Q^(-(5/2):ℝ)*x i*x i)=_
  have hS : (∑ i : Ix3,3*Q^(-(5/2):ℝ)*x i*x i)=(3*Q^(-(5/2):ℝ))*graphNewtonQ x := by
    unfold graphNewtonQ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hS,hPow]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change graphNewtonScale*(3*((graphNewtonQ x+t)*Q^(-(5/2):ℝ))-3*Q^(-(5/2):ℝ)*graphNewtonQ x)=
    3*graphNewtonScale*t*Q^(-(5/2):ℝ)
  ring

theorem actualNewtonRegular_hessian_uniform_near_price
    (t : ℝ) (ht : 0<t) (x : SpaceModel) (hx : x≠0) (i j : Ix3) :
    |graphNewtonRegularHessian t x i j|≤4*graphNewtonScale*‖x‖^(-3:ℝ) := by
  let R := graphNewtonQ x
  let Q := R+t
  have r0 : 0<R := by change 0<graphNewtonQ x; rw [graphNewtonQ_norm]; positivity
  have q0 : 0<Q := add_pos r0 ht
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hP₃ := Real.rpow_le_rpow_of_nonpos r0 (le_add_of_nonneg_right ht.le : R≤Q)
    (by norm_num : (-(3/2):ℝ)≤0)
  have hP₅ := Real.rpow_le_rpow_of_nonpos r0 (le_add_of_nonneg_right ht.le : R≤Q)
    (by norm_num : (-(5/2):ℝ)≤0)
  have hE : |(if i=j then (1:ℝ) else 0)|≤1 := by split <;> norm_num
  have hX : |x i| * |x j|≤R := by
    change _≤graphNewtonQ x
    rw [graphNewtonQ_norm,pow_two]
    exact mul_le_mul (actualNewton_coordinate_abs_le_norm x i) (actualNewton_coordinate_abs_le_norm x j)
      (abs_nonneg _) (norm_nonneg _)
  have hR : R*R^(-(5/2):ℝ)=R^(-(3/2):ℝ) := by
    calc
      _ = R^(1:ℝ)*R^(-(5/2):ℝ) := by rw [Real.rpow_one]
      _ = R^((1:ℝ)+(-(5/2):ℝ)) := (Real.rpow_add r0 _ _).symm
      _ = _ := by norm_num
  have hLen : R^(-(3/2):ℝ)=‖x‖^(-3:ℝ) := by
    change graphNewtonQ x^(-(3/2):ℝ)=_
    rw [actualNewton_q_rpow_length]
    norm_num
  unfold graphNewtonRegularHessian
  change |graphNewtonScale*(Q^(-(3/2):ℝ)*(if i=j then 1 else 0)-3*Q^(-(5/2):ℝ)*x i*x j)|≤_
  rw [abs_mul,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hc).trans ?_
  simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg q0.le _),abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  have h₁ := mul_le_mul hP₃ hE (abs_nonneg _) (Real.rpow_nonneg r0.le _)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hP₅ (by norm_num : (0:ℝ)≤3)) hX
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  rw [mul_one] at h₁
  have eq : 3*R^(-(5/2):ℝ)*R=3*R^(-(3/2):ℝ) := by rw [mul_assoc,mul_comm (R^(-(5/2):ℝ)) R,hR]
  rw [eq] at h₂
  have h := add_le_add h₁ h₂
  rw [←mul_assoc] at h
  rw [←hLen]
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewtonRegular_hessian_slots
#print axioms EMClassification.Tod4.actualNewtonRegular_trace
#print axioms EMClassification.Tod4.actualNewtonRegular_hessian_uniform_near_price
