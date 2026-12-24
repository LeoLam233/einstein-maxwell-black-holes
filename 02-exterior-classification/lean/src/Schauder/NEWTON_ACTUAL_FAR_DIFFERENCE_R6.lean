import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DERIVATIVE_R4
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Real mean-value entirely on a one-dimensional far segment;
this avoids elaborating a dependent arbitrary convex-space bound. -/
namespace EMClassification.Tod4
open Set Filter Metric
open scoped Topology
noncomputable section

theorem actualNewton_hessian_differentiable_off_pole
    (x : SpaceModel) (i j : Ix3) (hx : x≠0) :
    DifferentiableAt ℝ (fun y=>graphNewtonHessian y i j) x := by
  let I : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  let J : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) j
  let e : ℝ := if i=j then 1 else 0
  have hA := (actualGraphNewtonQ_rpow x 0 (-(3/2):ℝ) hx).mul_const e
  have hB := (((actualGraphNewtonQ_rpow x 0 (-(5/2):ℝ) hx).const_mul 3).mul I.hasFDerivAt).mul J.hasFDerivAt
  exact ((hA.sub hB).const_mul graphNewtonScale).differentiableAt

theorem actualNewton_farSegment_radius (x y : SpaceModel) (t : ℝ) (ht : t∈Icc (0:ℝ) 1)
    (hStep : ‖y-x‖≤‖x‖/2) :
    ‖x‖/2≤‖x+t • (y-x)‖ := by
  let a := t • (y-x)
  have hA : ‖a‖≤‖x‖/2 := by
    change ‖t • (y-x)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hStep
  have h := norm_add_le (x+a) (-a)
  rw [add_neg_cancel_right,norm_neg] at h
  change ‖x‖/2≤‖x+a‖
  linarith only [h,hA]

theorem actualNewton_farSegment_scalar_slope (x y : SpaceModel) (i j : Ix3) (hx : x≠0)
    (hStep : ‖y-x‖≤‖x‖/2) :
    ∃ t : ℝ, t∈Ioo (0:ℝ) 1 ∧
      graphNewtonHessian y i j-graphNewtonHessian x i j=
        fderiv ℝ (fun z=>graphNewtonHessian z i j) (x+t • (y-x)) (y-x) := by
  let z := fun t : ℝ => x+t • (y-x)
  let K := fun p : SpaceModel=>graphNewtonHessian p i j
  let F := K ∘ z
  have hR : 0<‖x‖ := norm_pos_iff.mpr hx
  have z0 : z 0=x := by simp [z]
  have z1 : z 1=y := by simp [z]
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt F (fderiv ℝ K (z t) (y-x)) t := by
    have hs : HasDerivAt z (y-x) t := by
      simpa only [z,id_eq,one_smul] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    have hN : z t≠0 := by
      intro h
      have b := actualNewton_farSegment_radius x y t ht hStep
      change ‖x‖/2≤‖z t‖ at b
      rw [h,norm_zero] at b
      linarith only [hR,b]
    exact ((actualNewton_hessian_differentiable_off_pole (z t) i j hN).hasFDerivAt.comp_hasDerivAt t hs)
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F zero_lt_one
    (fun w hw=>(hD w hw).continuousAt.continuousWithinAt)
    (fun w hw=>(hD w (Ioo_subset_Icc_self hw)).differentiableAt.differentiableWithinAt)
  rw [(hD t (Ioo_subset_Icc_self ht)).deriv] at he
  have E : F 1=K y := congrArg K z1
  have E₀ : F 0=K x := congrArg K z0
  rw [E,E₀,sub_zero,div_one] at he
  exact ⟨t,ht,he.symm⟩

theorem actualNewton_hessian_far_segment_difference
    (x y : SpaceModel) (i j : Ix3) (hx : x≠0) (hStep : ‖y-x‖≤‖x‖/2) :
    |graphNewtonHessian y i j-graphNewtonHessian x i j| ≤
      (384*graphNewtonScale)*‖x‖^(-4:ℝ)*‖y-x‖ := by
  obtain ⟨t,ht,hT⟩ := actualNewton_farSegment_scalar_slope x y i j hx hStep
  let r := ‖x‖
  let w := x+t • (y-x)
  have hr : 0<r := norm_pos_iff.mpr hx
  have hW : r/2≤‖w‖ := actualNewton_farSegment_radius x y t (Ioo_subset_Icc_self ht) hStep
  have hne : w≠0 := by
    intro h
    rw [h,norm_zero] at hW
    linarith only [hr,hW]
  have hc : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hP := actualNewton_hessian_derivative_price w (y-x) i j hne
  have hMono := Real.rpow_le_rpow_of_nonpos (by positivity : 0<r/2) hW (by norm_num : (-4:ℝ)≤0)
  have hR : (r/2)^(-4:ℝ)=16*r^(-4:ℝ) := by
    rw [Real.div_rpow hr.le (by norm_num : (0:ℝ)≤2)]
    have hb : (2:ℝ)^(-4:ℝ)=1/16 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      norm_num
    rw [hb]
    ring
  rw [hR] at hMono
  rw [hT]
  refine hP.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMono
    (by positivity : 0≤24*graphNewtonScale)) (norm_nonneg _)).trans_eq ?_)
  change _=384*graphNewtonScale*r^(-4:ℝ)*‖y-x‖
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_farSegment_radius
#print axioms EMClassification.Tod4.actualNewton_farSegment_scalar_slope
#print axioms EMClassification.Tod4.actualNewton_hessian_far_segment_difference
