import C30RSeatSpin.OriginalPhysicalTwoDifferentMarkedSpherePointsInTheSameOpenHemispherePayTheOddUnitSecantAndItsNonclosingLift

/-! Do not lift directions separately at different base points. The
two true marks define one rotation-valued field on the whole physical
parameter space. In any actual local unit-angle parametrization, its
lift on the whole base room times the real angular line is coherent,
and going one full physical circle changes exactly the central sign. -/
namespace EMClassification.Tod3.SpinClifford
open Set Function Filter Metric Topology PairedGeometry
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

private theorem actualAngularSecantDotSelfPositive (x : Tangent) (hx : x≠0) : 0 < dot x x := by
  have p : 0≤dot x x := by
    unfold dot
    nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  refine lt_of_le_of_ne p ?_
  intro h
  apply hx
  have a : x 0=0 := by
    unfold dot at h
    nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have b : x 1=0 := by
    unfold dot at h
    nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have c : x 2=0 := by
    unfold dot at h
    nlinarith only [h,sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  funext i
  fin_cases i <;> assumption

private theorem actualAngularSecantWholeTriad (n w : Tangent)
    (hn : dot n n=1) (hw : dot w w=1) (nw : dot n w=0) :
    (actualAngularOddSecantFrame n w).transpose*actualAngularOddSecantFrame n w=1 ∧
      (actualAngularOddSecantFrame n w).det=1 := by
  let K := cross3 n w
  have wn : dot w n=0 := by
    calc _=dot n w := by unfold dot; ring
         _=_ := nw
  have nk : dot n K=0 := by simp [K,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have kn : dot K n=0 := by simp [K,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have wk : dot w K=0 := by simp [K,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have kw : dot K w=0 := by simp [K,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
  have kk : dot K K=1 := calc
    _=dot n n*dot w w-(dot n w)^2 := by simp [K,cross3,dot,Matrix.vecHead,Matrix.vecTail] <;> ring
    _=_ := by rw [hn,hw,nw]; norm_num
  have price (i j : Ix3) : ((actualAngularOddSecantFrame n w).transpose*actualAngularOddSecantFrame n w) i j =
      dot ((![n,w,K] : Ix3→Tangent) i) ((![n,w,K] : Ix3→Tangent) j) := by
    simp [actualAngularOddSecantFrame,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_three,dot,K]
  refine ⟨?_,?_⟩
  · ext i j
    rw [price]
    fin_cases i <;> fin_cases j <;> norm_num [K,Matrix.one_apply,hn,hw,nw,wn,nk,kn,wk,kw,kk]
  · calc
      _=dot K K := by
        simp [actualAngularOddSecantFrame,Matrix.det_fin_three,K,cross3,dot]
        ring
      _=_ := kk

theorem the_same_two_true_hemisphere_marks_on_the_whole_angular_direction_family_define_one_continuous_odd_secant_rotation
    {Z : Type*} [TopologicalSpace Z] (i : Z→Z) (n u v : C(Z,Tangent))
    (unitN : ∀z,dot (n z) (n z)=1) (unitU : ∀z,dot (u z) (u z)=1) (unitV : ∀z,dot (v z) (v z)=1)
    (up : ∀z,0<dot (n z) (u z)) (vp : ∀z,0<dot (n z) (v z)) (distinct : ∀z,u z≠v z)
    (base : ∀z,n (i z)=n z) (plus : ∀z,u (i z)=v z) (minus : ∀z,v (i z)=u z) :
    ∃ W : C(Z,Tangent),∃ R : C(Z,SpinRealMatrix),
      (∀z,W z=(Real.sqrt (dot (actualOriginalAngularSecantProjection (n z) (u z) (v z))
        (actualOriginalAngularSecantProjection (n z) (u z) (v z))))⁻¹ •
        actualOriginalAngularSecantProjection (n z) (u z) (v z)) ∧
      (∀z,dot (W z) (W z)=1 ∧ dot (n z) (W z)=0 ∧ W (i z)= -W z) ∧
      (∀z,R z=actualAngularOddSecantFrame (n z) (W z)) ∧
      (∀z,(R z).transpose*R z=1 ∧ (R z).det=1) ∧
      ∀z,R (i z)=R z*actualSpinCoverDiagonal 1 := by
  let P (z : Z) := actualOriginalAngularSecantProjection (n z) (u z) (v z)
  have nz (z : Z) : P z≠0 :=
    the_two_distinct_actual_unit_marks_have_nonzero_projected_difference_in_their_common_positive_hemisphere
      (n z) (u z) (v z) (unitU z) (unitV z) (up z) (vp z) (distinct z)
  have pos (z : Z) : 0<dot (P z) (P z) := actualAngularSecantDotSelfPositive _ (nz z)
  have pc : Continuous P := by
    have cn := n.continuous
    have cu := u.continuous
    have cv := v.continuous
    unfold P actualOriginalAngularSecantProjection dot
    fun_prop
  let r (z : Z) := Real.sqrt (dot (P z) (P z))
  have rp (z : Z) : 0<r z := Real.sqrt_pos.2 (pos z)
  have rc : Continuous r := by unfold r dot; fun_prop
  let W : C(Z,Tangent) := ⟨fun z=>(r z)⁻¹ • P z,(rc.inv₀ (fun z=>(rp z).ne')).smul pc⟩
  have perp (z : Z) : dot (n z) (P z)=0 := by
    let a := dot (n z) (u z-v z)
    have eq : dot (n z) (P z)=a-a*dot (n z) (n z) := by
      change dot (n z) (u z-v z-a•n z)=a-a*dot (n z) (n z)
      unfold a dot
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,unitN,mul_one,sub_self]
  have normW (z : Z) : dot (W z) (W z)=1 := by
    have eq : dot (W z) (W z)=(r z)⁻¹^2*dot (P z) (P z) := by
      change dot ((r z)⁻¹ • P z) ((r z)⁻¹ • P z)=_
      unfold dot
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    have r2 : (r z)^2=dot (P z) (P z) := Real.sq_sqrt (pos z).le
    rw [eq,←r2,←mul_pow,inv_mul_cancel₀ (rp z).ne',one_pow]
  have normN (z : Z) : dot (n z) (W z)=0 := by
    have eq : dot (n z) (W z)=(r z)⁻¹*dot (n z) (P z) := by
      change dot (n z) ((r z)⁻¹ • P z)=_
      unfold dot
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,perp,mul_zero]
  have flip (z : Z) : P (i z)= -P z := by
    change actualOriginalAngularSecantProjection (n (i z)) (u (i z)) (v (i z))=_
    rw [base,plus,minus]
    funext a
    unfold P actualOriginalAngularSecantProjection dot
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have same (z : Z) : r (i z)=r z := by
    unfold r
    rw [flip]
    congr 1
    unfold dot
    simp only [Pi.neg_apply,neg_mul_neg]
  have odd (z : Z) : W (i z)= -W z := by
    change (r (i z))⁻¹ • P (i z)=-((r z)⁻¹ • P z)
    rw [same,flip,smul_neg]
  have mc : Continuous (fun z=>actualAngularOddSecantFrame (n z) (W z)) := by
    apply continuous_matrix
    intro a b
    have nc (j : Ix3) : Continuous (fun t=>n t j) := (continuous_apply j).comp n.continuous
    have wc (j : Ix3) : Continuous (fun t=>W t j) := (continuous_apply j).comp W.continuous
    fin_cases b
    · exact nc a
    · exact wc a
    · fin_cases a <;> simp only [actualAngularOddSecantFrame,Matrix.cons_val_two,cross3] <;> fun_prop (disch := assumption)
  let R : C(Z,SpinRealMatrix) := ⟨_,mc⟩
  refine ⟨W,R,fun _=>rfl,fun z=>⟨normW z,normN z,odd z⟩,fun _=>rfl,
    fun z=>actualAngularSecantWholeTriad _ _ (unitN z) (normW z) (normN z),?_⟩
  intro z
  change actualAngularOddSecantFrame (n (i z)) (W (i z)) =
    actualAngularOddSecantFrame (n z) (W z)*actualSpinCoverDiagonal 1
  rw [base,odd]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [actualAngularOddSecantFrame,actualSpinCoverDiagonal,
    actualSpinCoverDiagSlots,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply,cross3] <;> ring

theorem each_actual_simply_connected_angular_room_has_one_quaternion_over_all_its_base_points_and_the_whole_angle_line_with_the_same_odd_return
    {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    [ContractibleSpace B] (i : Z→Z) (R : C(Z,SpinRealMatrix))
    (SO : ∀z,(R z).transpose*R z=1 ∧ (R z).det=1)
    (half : ∀z,R (i z)=R z*actualSpinCoverDiagonal 1)
    (F : C(B×ℝ,Z)) (dir : ∀ b t,F (b,t+1)=i (F (b,t)))
    (b₀ : B) (q₀ : NativeSpinQuaternion) (qN : nativeSpinQNorm q₀=1)
    (qR : nativeSpinQMatrix q₀=R (F (b₀,0))) :
    ∃ Q : C(B×ℝ,NativeSpinQuaternion), Q (b₀,0)=q₀ ∧
      (∀p,nativeSpinQNorm (Q p)=1 ∧ nativeSpinQMatrix (Q p)=R (F p)) ∧
      ∀b t,Q (b,t+2)= -Q (b,t) := by
  obtain ⟨Q,⟨read,anchor⟩,_⟩ :=
    actual_continuous_original_SO3_rotation_has_one_lift_with_its_prescribed_real_quaternion
      (R.comp F) (fun x=>SO (F x)) (b₀,0) q₀ qN qR
  refine ⟨Q,anchor,read,?_⟩
  intro b t
  let par : C(ℝ,B×ℝ) := ⟨fun s=>(b,s),continuous_const.prodMk continuous_id⟩
  exact any_actual_continuous_quaternion_of_an_odd_stable_angular_frame_changes_sign_after_one_full_turn
    (R.comp (F.comp par)) (fun s=>SO (F (b,s))) (fun s=>by
      change R (F (b,s+1))=R (F (b,s))*actualSpinCoverDiagonal 1
      rw [dir,half]) (Q.comp par) (fun s=>read (b,s)) t

#print axioms the_same_two_true_hemisphere_marks_on_the_whole_angular_direction_family_define_one_continuous_odd_secant_rotation
#print axioms each_actual_simply_connected_angular_room_has_one_quaternion_over_all_its_base_points_and_the_whole_angle_line_with_the_same_odd_return
end
end EMClassification.Tod3.SpinClifford
