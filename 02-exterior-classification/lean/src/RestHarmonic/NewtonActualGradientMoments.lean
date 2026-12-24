import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DIFFERENCE_R6

/-! The actual Newton gradient, with the original −1/(4πr)
normalization, pays r⁻² and its true center-to-center difference
pays r⁻³ |dx|. Both are native three-dimensional statements
for the same kernel, not one-dimensional radial witnesses. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem actual_rest_Newton_gradient_exact_norm_slots (x : SpaceModel) (i : Ix3) :
    graphNewtonGradient x i=graphNewtonScale*‖x‖^(-3:ℝ)*x i := by
  unfold graphNewtonGradient
  rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(3/2):ℝ)= -3 by norm_num]

theorem actual_rest_Newton_gradient_size (x : SpaceModel) (i : Ix3) :
    |graphNewtonGradient x i|≤graphNewtonScale*‖x‖^(-2:ℝ) := by
  by_cases X : x=0
  · subst x
    simp [graphNewtonGradient,Real.zero_rpow (by norm_num : (-2:ℝ)≠0)]
  · let r := ‖x‖
    have p : 0<r := norm_pos_iff.mpr X
    have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
    have u := actualNewton_coordinate_abs_le_norm x i
    rw [actual_rest_Newton_gradient_exact_norm_slots,abs_mul,abs_mul,abs_of_nonneg a,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    refine (mul_le_mul_of_nonneg_left u (mul_nonneg a (Real.rpow_nonneg p.le _))).trans_eq ?_
    change graphNewtonScale*r^(-3:ℝ)*r=graphNewtonScale*r^(-2:ℝ)
    rw [mul_assoc,show r^(-3:ℝ)*r=r^(-2:ℝ) by
      calc
        _=r^(-3:ℝ)*r^(1:ℝ) := by rw [Real.rpow_one]
        _=_ := by rw [←Real.rpow_add p]; norm_num]

theorem actual_rest_Newton_gradient_diff_at (x : SpaceModel) (i : Ix3) (x0 : x≠0) :
    DifferentiableAt ℝ (fun y=>graphNewtonGradient y i) x := by
  let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  exact (((actualGraphNewtonQ_rpow x 0 (-(3/2):ℝ) x0).const_mul graphNewtonScale).mul L.hasFDerivAt).differentiableAt

theorem actual_rest_Newton_gradient_direction_read (x u : SpaceModel) (i : Ix3) (x0 : x≠0) :
    fderiv ℝ (fun y=>graphNewtonGradient y i) x u =
      graphNewtonScale*(‖x‖^(-3:ℝ)*u i-3*‖x‖^(-5:ℝ)*(∑ k : Ix3,x k*u k)*x i) := by
  let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have D := congrArg (fun W : SpaceModel→L[ℝ]ℝ=>W u)
    (((actualGraphNewtonQ_rpow x u (-(3/2):ℝ) x0).const_mul graphNewtonScale).mul L.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>graphNewtonGradient y i) x u=_ at D
  rw [D]
  have U : L u=u i := rfl
  have X : L x=x i := rfl
  simp only [add_apply,smul_apply,smul_eq_mul,
    actualGraphNewtonQ_first,U,X]
  rw [show (-(3/2):ℝ)-1= -(5/2:ℝ) by norm_num,actualNewton_q_rpow_length,actualNewton_q_rpow_length]
  rw [show 2*(-(3/2):ℝ)= -3 by norm_num,show 2*(-(5/2):ℝ)= -5 by norm_num]
  ring

theorem actual_rest_Newton_gradient_direction_price (x u : SpaceModel) (i : Ix3) (x0 : x≠0) :
    |fderiv ℝ (fun y=>graphNewtonGradient y i) x u|≤
      (4*graphNewtonScale)*‖x‖^(-3:ℝ)*‖u‖ := by
  let r := ‖x‖
  let s := ∑ k : Ix3,x k*u k
  have r0 : 0<r := norm_pos_iff.mpr x0
  have a0 : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have h1 : |r^(-3:ℝ)*u i|≤r^(-3:ℝ)*‖u‖ := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg r0.le _)]
    exact mul_le_mul_of_nonneg_left (actualNewton_coordinate_abs_le_norm u i) (by positivity)
  have R : r^(-5:ℝ)*r^2=r^(-3:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add r0]
    norm_num
  have h2 : |3*r^(-5:ℝ)*s*x i|≤3*r^(-3:ℝ)*‖u‖ := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(3:ℝ)),
      abs_of_nonneg (Real.rpow_nonneg r0.le _)]
    have hS : |s|≤r*‖u‖ := actualNewton_coordinate_dot_le x u
    have hX : |x i|≤r := actualNewton_coordinate_abs_le_norm x i
    calc
      _≤3*r^(-5:ℝ)*(r*‖u‖)*r := by gcongr
      _=3*(r^(-5:ℝ)*r^2)*‖u‖ := by ring
      _=_ := by rw [R]
  rw [actual_rest_Newton_gradient_direction_read x u i x0,abs_mul,abs_of_nonneg a0]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) a0).trans_eq (by ring)

theorem actual_rest_Newton_gradient_far_segment_difference
    (x y : SpaceModel) (i : Ix3) (x0 : x≠0) (hstep : ‖y-x‖≤‖x‖/2) :
    |graphNewtonGradient y i-graphNewtonGradient x i|≤
      (32*graphNewtonScale)*‖x‖^(-3:ℝ)*‖y-x‖ := by
  let z := fun t : ℝ=>x+t • (y-x)
  let j := fun w=>graphNewtonGradient w i
  let F := j ∘ z
  let r := ‖x‖
  have r0 : 0<r := norm_pos_iff.mpr x0
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt F (fderiv ℝ j (z t) (y-x)) t := by
    have hz : HasDerivAt z (y-x) t := by
      simpa only [z,id_eq,one_smul] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    have H := actualNewton_farSegment_radius x y t ht hstep
    have p : 0<‖z t‖ := (half_pos r0).trans_le H
    exact (actual_rest_Newton_gradient_diff_at (z t) i (norm_pos_iff.mp p)).hasFDerivAt.comp_hasDerivAt t hz
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope F zero_lt_one
    (fun u hu=>(hD u hu).continuousAt.continuousWithinAt)
    (fun u hu=>(hD u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
  have E0 : F 0=graphNewtonGradient x i := by simp [F,j,z]
  have E1 : F 1=graphNewtonGradient y i := by simp [F,j,z]
  rw [(hD t (Ioo_subset_Icc_self ht)).deriv,E0,E1,sub_zero,div_one] at eq
  have b : r/2≤‖z t‖ := actualNewton_farSegment_radius x y t (Ioo_subset_Icc_self ht) hstep
  have zz : z t≠0 := norm_pos_iff.mp ((half_pos r0).trans_le b)
  have R : (r/2)^(-3:ℝ)=8*r^(-3:ℝ) := by
    rw [Real.div_rpow r0.le (by norm_num : (0:ℝ)≤2)]
    have e : (2:ℝ)^(-3:ℝ)=1/8 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      norm_num
    rw [e]
    ring
  have b' := Real.rpow_le_rpow_of_nonpos (half_pos r0) b (by norm_num : (-3:ℝ)≤0)
  rw [R] at b'
  rw [←eq]
  have H := actual_rest_Newton_gradient_direction_price (z t) (y-x) i zz
  refine H.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b' (by unfold graphNewtonScale; positivity)) (norm_nonneg _)).trans_eq ?_)
  change 4*graphNewtonScale*(8*r^(-3:ℝ))*‖y-x‖=_
  ring

#print axioms actual_rest_Newton_gradient_size
#print axioms actual_rest_Newton_gradient_direction_read
#print axioms actual_rest_Newton_gradient_far_segment_difference
end
end EMClassification.Tod3.RestNewton