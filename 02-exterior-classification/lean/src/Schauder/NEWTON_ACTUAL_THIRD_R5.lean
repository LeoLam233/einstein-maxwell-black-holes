import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_R5
import TOD4_HORIZONTAL_CONTACT_DQ_ACTUAL_BOUND_R5

/-! Actual third derivative of the Euclidean Newton potential off
the pole, retaining all mixed same-coordinate factors. This is
the derivative used on the far side of the C30R Schauder split. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_coordinate_abs_le_norm (x : SpaceModel) (i : Ix3) :
    |x i|≤‖x‖ := by
  let v : V3 := fun j=>x j
  have hx : sq3 v=graphNewtonQ x := by
    have h1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
    have h2 : (Fin.succ (Fin.succ (0:Fin 1)) : Fin 3)=2 := rfl
    simp only [sq3,dot3,graphNewtonQ,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,v,h1,h2,pow_two]
    exact add_assoc _ _ _
  have h := contactOriented_slot_le_sqrt v i
  rw [hx,graphNewtonQ_norm,Real.sqrt_sq (norm_nonneg _)] at h
  exact h

theorem actualNewton_hessian_off_pole_third
    (x u : SpaceModel) (i j : Ix3) (hx : x≠0) :
    let Q := graphNewtonQ x
    let s := ∑ k : Ix3,x k*u k
    let ε : ℝ := if i=j then 1 else 0
    fderiv ℝ (fun y=>graphNewtonHessian y i j) x u =
      graphNewtonScale *
        (-(3*Q^(-(5/2):ℝ)*s*ε) + 15*Q^(-(7/2):ℝ)*s*x i*x j
          -3*Q^(-(5/2):ℝ)*u i*x j-3*Q^(-(5/2):ℝ)*x i*u j) := by
  let I : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  let J : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) j
  let a : ℝ := if i=j then 1 else 0
  have hA := (actualGraphNewtonQ_rpow x u (-(3/2):ℝ) hx).mul_const a
  have hB := (((actualGraphNewtonQ_rpow x u (-(5/2):ℝ) hx).const_mul 3).mul I.hasFDerivAt).mul J.hasFDerivAt
  have H := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L u) (((hA.sub hB).const_mul graphNewtonScale).fderiv)
  change fderiv ℝ (fun y=>graphNewtonHessian y i j) x u=_ at H
  rw [H]
  simp only [smul_apply,smul_eq_mul,sub_apply,add_apply,actualGraphNewtonQ_first]
  have e1 : (-(3/2):ℝ)-1= -(5/2) := by norm_num
  have e2 : (-(5/2):ℝ)-1= -(7/2) := by norm_num
  rw [e1,e2]
  change graphNewtonScale*_ = graphNewtonScale*_
  have hI (z : SpaceModel) : I z=z i := rfl
  have hJ (z : SpaceModel) : J z=z j := rfl
  simp only [Pi.mul_apply,hI,hJ,a]
  ring

theorem actualNewton_hessian_size
    (x : SpaceModel) (i j : Ix3) (hx : x≠0) :
    |graphNewtonHessian x i j| ≤ (4*graphNewtonScale)*graphNewtonQ x^(-(3/2):ℝ) := by
  let Q := graphNewtonQ x
  have hQ : 0<Q := by rw [show Q=‖x‖^2 from graphNewtonQ_norm x]; positivity
  have hP : Q^(-(3/2):ℝ)=Q*Q^(-(5/2):ℝ) := by
    calc
      _ = Q^((1:ℝ)+(-(5/2):ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add hQ,Real.rpow_one]
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hε : |(if i=j then (1:ℝ) else 0)|≤1 := by split <;> norm_num
  have hXi : |x i| * |x j|≤Q := by
    rw [show Q=‖x‖^2 from graphNewtonQ_norm x,pow_two]
    exact mul_le_mul (actualNewton_coordinate_abs_le_norm x i) (actualNewton_coordinate_abs_le_norm x j)
      (abs_nonneg _) (norm_nonneg _)
  change |graphNewtonScale*(Q^(-(3/2):ℝ)*(if i=j then 1 else 0)-
      3*Q^(-(5/2):ℝ)*x i*x j)|≤_
  rw [abs_mul,abs_of_nonneg hc]
  have hp1 : 0≤Q^(-(3/2):ℝ) := Real.rpow_nonneg hQ.le _
  have hp2 : 0≤Q^(-(5/2):ℝ) := Real.rpow_nonneg hQ.le _
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hc).trans ?_
  repeat rw [abs_mul]
  rw [abs_of_nonneg hp1,abs_of_nonneg hp2,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  have h₁ := mul_le_mul_of_nonneg_left hε hp1
  have h₂ := mul_le_mul_of_nonneg_left hXi (by positivity : 0≤3*Q^(-(5/2):ℝ))
  have B := add_le_add h₁ h₂
  rw [mul_one] at B
  have H : Q^(-(3/2):ℝ)+3*Q^(-(5/2):ℝ)*Q=4*Q^(-(3/2):ℝ) := by
    rw [hP]
    ring
  have hB := B.trans_eq H
  have hE : Q^(-(3/2):ℝ) * |(if i=j then 1 else 0)| + 3*Q^(-(5/2):ℝ) * |x i| * |x j| ≤
      4*Q^(-(3/2):ℝ) := by simpa only [mul_assoc] using hB
  apply (mul_le_mul_of_nonneg_left hE hc).trans_eq
  change graphNewtonScale*(4*Q^(-(3/2):ℝ)) = (4*graphNewtonScale)*Q^(-(3/2):ℝ)
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_coordinate_abs_le_norm
#print axioms EMClassification.Tod4.actualNewton_hessian_off_pole_third
#print axioms EMClassification.Tod4.actualNewton_hessian_size