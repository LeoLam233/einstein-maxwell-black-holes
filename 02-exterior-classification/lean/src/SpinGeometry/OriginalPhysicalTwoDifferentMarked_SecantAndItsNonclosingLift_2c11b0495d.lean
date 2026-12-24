import C30RSeatSpin.OriginalPhysicalAnOddActualAngularSecantMakesItsOwnStableFrameQuaternionLiftAntipodalR2

/-! A topological marking of the physical angular component is sufficient
for this step. No derivative of that marking is used: distinct points
in an open hemisphere cannot have the same orthogonal projection. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function PairedGeometry Topology
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

def actualOriginalAngularSecantProjection (n u v : Tangent) : Tangent :=
  u-v-dot n (u-v) • n

theorem the_two_distinct_actual_unit_marks_have_nonzero_projected_difference_in_their_common_positive_hemisphere
    (n u v : Tangent) (hu : dot u u=1) (hv : dot v v=1)
    (up : 0<dot n u) (vp : 0<dot n v) (diff : u≠v) :
    actualOriginalAngularSecantProjection n u v≠0 := by
  intro no
  let a := dot n (u-v)
  have line : u-v=a • n := sub_eq_zero.mp no
  have eu : dot (u+v) (u-v)=0 := by
    unfold dot at hu hv ⊢
    simp only [Pi.add_apply,Pi.sub_apply] 
    linear_combination hu-hv
  have sum : dot (u+v) (a • n)=a*(dot n u+dot n v) := by
    unfold dot
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [line,sum] at eu
  have az := (mul_eq_zero.mp eu).resolve_right (ne_of_gt (add_pos up vp))
  rw [az,zero_smul] at line
  exact diff (sub_eq_zero.mp line)

private theorem real_square_pos_of_nonzero_actual_three_vector (x : Tangent) (hx : x≠0) :
    0<dot x x := by
  have p : 0≤dot x x := by
    unfold dot
    nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  refine lt_of_le_of_ne p ?_
  intro h
  apply hx
  funext i
  have a : x 0=0 := by
    unfold dot at h
    nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have b : x 1=0 := by
    unfold dot at h
    nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have c : x 2=0 := by
    unfold dot at h
    nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  fin_cases i <;> assumption

theorem the_actual_hemisphere_marks_exchanged_at_the_half_turn_give_an_odd_unit_secant_and_their_nonclosing_real_quaternion_lift
    (n : Tangent) (hn : dot n n=1) (u v : C(ℝ,Tangent))
    (unitU : ∀t,dot (u t) (u t)=1) (unitV : ∀t,dot (v t) (v t)=1)
    (up : ∀t,0<dot n (u t)) (vp : ∀t,0<dot n (v t)) (diff : ∀t,u t≠v t)
    (halfU : ∀t,u (t+1)=v t) (halfV : ∀t,v (t+1)=u t) :
    ∃ w : C(ℝ,Tangent),
      (∀t,w t=(Real.sqrt (dot (actualOriginalAngularSecantProjection n (u t) (v t))
        (actualOriginalAngularSecantProjection n (u t) (v t))))⁻¹ •
          actualOriginalAngularSecantProjection n (u t) (v t)) ∧
      (∀t,dot (w t) (w t)=1 ∧ dot n (w t)=0 ∧ w (t+1)=-w t) ∧
      ∃ L : C(ℝ,NativeSpinQuaternion),
        (∀t,nativeSpinQNorm (L t)=1 ∧ nativeSpinQMatrix (L t)=actualAngularOddSecantFrame n (w t)) ∧
        ∀t,L (t+2)=-L t := by
  let z (t : ℝ) := actualOriginalAngularSecantProjection n (u t) (v t)
  have nz (t : ℝ) : z t≠0 :=
    the_two_distinct_actual_unit_marks_have_nonzero_projected_difference_in_their_common_positive_hemisphere
      n (u t) (v t) (unitU t) (unitV t) (up t) (vp t) (diff t)
  have pos (t : ℝ) : 0<dot (z t) (z t) := real_square_pos_of_nonzero_actual_three_vector _ (nz t)
  have zc : Continuous z := by
    have cu := u.continuous
    have cv := v.continuous
    unfold z actualOriginalAngularSecantProjection dot
    fun_prop
  let r (t : ℝ) := Real.sqrt (dot (z t) (z t))
  have rpos (t : ℝ) : 0<r t := Real.sqrt_pos.2 (pos t)
  have rc : Continuous r := by unfold r dot; fun_prop
  let w : C(ℝ,Tangent) :=
    ⟨fun t=>(r t)⁻¹ • z t,(rc.inv₀ (fun t=>(rpos t).ne')).smul zc⟩
  have wz (t : ℝ) : dot n (z t)=0 := by
    let a := dot n (u t-v t)
    have eq : dot n (z t)=a-a*dot n n := by
      change dot n (u t-v t-a•n)=a-a*dot n n
      unfold a dot
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,hn,mul_one,sub_self]
  have wnorm (t : ℝ) : dot (w t) (w t)=1 := by
    have eq : dot (w t) (w t)=(r t)⁻¹^2*dot (z t) (z t) := by
      change dot ((r t)⁻¹ • z t) ((r t)⁻¹ • z t)=_
      unfold dot
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    have r2 : (r t)^2=dot (z t) (z t) := Real.sq_sqrt (pos t).le
    rw [eq,←r2,←mul_pow,inv_mul_cancel₀ (rpos t).ne',one_pow]
  have normal (t : ℝ) : dot n (w t)=0 := by
    have eq : dot n (w t)=(r t)⁻¹*dot n (z t) := by
      change dot n ((r t)⁻¹ • z t)=_
      unfold dot
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,wz,mul_zero]
  have zswap (t : ℝ) : z (t+1)=-z t := by
    change actualOriginalAngularSecantProjection n (u (t+1)) (v (t+1))=
      -actualOriginalAngularSecantProjection n (u t) (v t)
    rw [halfU,halfV]
    funext i
    unfold actualOriginalAngularSecantProjection dot
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have rsame (t : ℝ) : r (t+1)=r t := by
    unfold r
    rw [zswap]
    congr 1
    unfold dot
    simp only [Pi.neg_apply,neg_mul_neg]
  have odd (t : ℝ) : w (t+1)=-w t := by
    change (r (t+1))⁻¹ • z (t+1)=-((r t)⁻¹ • z t)
    rw [rsame,zswap,smul_neg]
  exact ⟨w,fun _=>rfl,fun t=>⟨wnorm t,normal t,odd t⟩,
    the_actual_normal_and_odd_unit_vector_have_a_nonclosing_quaternion_lift_in_the_same_stable_frame n hn w
      wnorm normal odd⟩

#print axioms the_two_distinct_actual_unit_marks_have_nonzero_projected_difference_in_their_common_positive_hemisphere
#print axioms the_actual_hemisphere_marks_exchanged_at_the_half_turn_give_an_odd_unit_secant_and_their_nonclosing_real_quaternion_lift
end
end EMClassification.Tod3.SpinClifford
