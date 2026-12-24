import C30RSeatSpin.OriginalPhysicalSingularTriangleChargeIsIndependentOfItsPhysicalFrame

/-! One genuine old angular unit-vector circle supplies a useful
finite-dimensional test for the stable frame cover. Two different
secants of the same actual sphere marking are exchanged by the real
half rotation. An odd direction in the actual normal plane therefore
has nontrivial quaternion monodromy, without needing a derivative of
the marking or a computation of its integer winding number. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function PairedGeometry
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

def actualAngularOddSecantFrame (n w : Tangent) : SpinRealMatrix :=
  fun i j=>(![n,w,cross3 n w] : Ix3→Tangent) j i

private theorem actual_angular_odd_secant_frame_is_a_real_positive_rotation (n w : Tangent)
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
  have price (i j : Ix3) : ((actualAngularOddSecantFrame n w).transpose*actualAngularOddSecantFrame n w) i j=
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

private theorem actual_angular_odd_secant_frame_half_turn (n w : Tangent) :
    actualAngularOddSecantFrame n (-w)=actualAngularOddSecantFrame n w*actualSpinCoverDiagonal 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualAngularOddSecantFrame,actualSpinCoverDiagonal,
    actualSpinCoverDiagSlots,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply,cross3] <;> ring

private theorem twice_the_same_actual_normal_half_turn_is_minus_one
    (q : NativeSpinQuaternion) :
    nativeSpinQProduct (nativeSpinQProduct q (actualSpinCoverCenter 1)) (actualSpinCoverCenter 1)=-q := by
  apply Prod.ext
  · simp [nativeSpinQProduct,actualSpinCoverCenter,cross3,dot]
  · funext i
    fin_cases i <;> simp [nativeSpinQProduct,actualSpinCoverCenter,cross3,dot]

theorem any_actual_continuous_quaternion_of_an_odd_stable_angular_frame_changes_sign_after_one_full_turn
    (R : C(ℝ,SpinRealMatrix)) (SO : ∀ t,(R t).transpose*R t=1 ∧ (R t).det=1)
    (half : ∀ t,R (t+1)=R t*actualSpinCoverDiagonal 1)
    (L : C(ℝ,NativeSpinQuaternion))
    (read : ∀ t,nativeSpinQNorm (L t)=1 ∧ nativeSpinQMatrix (L t)=R t) :
    ∀ t,L (t+2)=-L t := by
  let c := actualSpinCoverCenter 1
  have normc : nativeSpinQNorm c=1 := (actual_spin_Cayley_centers_are_real_lifts 1).1
  let P : C(ℝ,NativeSpinQuaternion) :=
    ⟨fun t=>nativeSpinQProduct (L t) c,
      actual_native_quaternion_product_is_continuous_on_its_true_two_fields L (ContinuousMap.const ℝ c)⟩
  have pr (t : ℝ) : nativeSpinQNorm (P t)=1 ∧ nativeSpinQMatrix (P t)=R (t+1) := by
    change nativeSpinQNorm (nativeSpinQProduct (L t) c)=1 ∧
      nativeSpinQMatrix (nativeSpinQProduct (L t) c)=R (t+1)
    rw [actual_spin_quaternion_norm_product,(read t).1,normc,one_mul,
      actual_spin_quaternion_real_rotation_composes,(read t).2,(actual_spin_Cayley_centers_are_real_lifts 1).2,half]
    exact ⟨rfl,rfl⟩
  let d := actualNativeRelativeSpinSign (L (0+1)) (P 0)
  let S : C(ℝ,NativeSpinQuaternion) := ⟨fun t=>actualSpinLiftSign d (P t),by
    by_cases e : d=0
    · simpa [actualSpinLiftSign,e] using P.continuous
    · simp only [actualSpinLiftSign,e,ite_false]
      change Continuous (-(P : ℝ→NativeSpinQuaternion))
      exact P.continuous.neg⟩
  let R' : C(ℝ,SpinRealMatrix) := ⟨fun t=>R (t+1),R.continuous.comp (continuous_id.add continuous_const)⟩
  let L' : C(ℝ,NativeSpinQuaternion) := ⟨fun t=>L (t+1),L.continuous.comp (continuous_id.add continuous_const)⟩
  obtain ⟨F,_,uniq⟩ := actual_continuous_original_SO3_rotation_has_one_lift_with_its_prescribed_real_quaternion
    R' (fun t=>SO (t+1)) 0 (L (0+1)) (read (0+1)).1 (read (0+1)).2
  have shift₁ : L'=F := uniq L' ⟨fun t=>read (t+1),rfl⟩
  have shift₂ : S=F := by
    apply uniq
    refine ⟨fun t=>?_,?_⟩
    · have Z := actual_spin_lift_sign_preserves_physical_matrix d (P t)
      exact ⟨Z.1.trans (pr t).1,Z.2.trans (pr t).2⟩
    · exact (actual_native_relative_spin_sign_reads (L (0+1)) (P 0)
        (read (0+1)).1 (pr 0).1 ((read (0+1)).2.trans (pr 0).2.symm)).2
  have liftHalf (t : ℝ) :
      L (t+1)=actualSpinLiftSign d (nativeSpinQProduct (L t) c) :=
    congrArg (fun T : C(ℝ,NativeSpinQuaternion)=>T t) (shift₁.trans shift₂.symm)
  have dd : d+d=0 := by
    rcases actual_mod_two_zero_or_one d with y|y
    · rw [y,zero_add]
    · rw [y]; decide
  intro t
  calc
    L (t+2)=L ((t+1)+1) := by congr 1; ring
    _=actualSpinLiftSign d (nativeSpinQProduct (actualSpinLiftSign d (nativeSpinQProduct (L t) c)) c) := by
      rw [liftHalf (t+1),liftHalf t]
    _=actualSpinLiftSign (d+d) (nativeSpinQProduct (nativeSpinQProduct (L t) c) c) := by
      have move (q : NativeSpinQuaternion) :
          nativeSpinQProduct (actualSpinLiftSign d q) c=actualSpinLiftSign d (nativeSpinQProduct q c) := by
        by_cases h : d=0
        · simp [actualSpinLiftSign,h]
        · simp [actualSpinLiftSign,h,actual_spin_quaternion_product_neg_left]
      rw [move,actual_spin_lift_sign_add]
    _=-L t := by rw [dd]; simpa only [actualSpinLiftSign,ite_true] using twice_the_same_actual_normal_half_turn_is_minus_one (L t)

theorem the_actual_normal_and_odd_unit_vector_have_a_nonclosing_quaternion_lift_in_the_same_stable_frame
    (n : Tangent) (hn : dot n n=1) (w : C(ℝ,Tangent))
    (hw : ∀t,dot (w t) (w t)=1) (nw : ∀t,dot n (w t)=0)
    (odd : ∀t,w (t+1)=-w t) :
    ∃ L : C(ℝ,NativeSpinQuaternion),
      (∀ t,nativeSpinQNorm (L t)=1 ∧ nativeSpinQMatrix (L t)=actualAngularOddSecantFrame n (w t)) ∧
      ∀t,L (t+2)=-L t := by
  have Rcont : Continuous (fun t : ℝ=>actualAngularOddSecantFrame n (w t)) := by
    apply continuous_matrix
    intro i j
    have wc (i : Ix3) : Continuous (fun t : ℝ=>w t i) := (continuous_apply i).comp w.continuous
    fin_cases j
    · exact continuous_const
    · exact wc i
    · fin_cases i <;> simp only [actualAngularOddSecantFrame,Matrix.cons_val_two,cross3] <;> fun_prop (disch := assumption)
  let R : C(ℝ,SpinRealMatrix) := ⟨_,Rcont⟩
  have SO (t : ℝ) := actual_angular_odd_secant_frame_is_a_real_positive_rotation n (w t) hn (hw t) (nw t)
  obtain ⟨q,qn,qr⟩ := one_actual_oriented_physical_rotation_has_a_unit_quaternion (R 0) (SO 0).1 (SO 0).2
  obtain ⟨L,⟨read,_⟩,_⟩ :=
    actual_continuous_original_SO3_rotation_has_one_lift_with_its_prescribed_real_quaternion R SO 0 q qn qr
  have half (t : ℝ) : R (t+1)=R t*actualSpinCoverDiagonal 1 := by
    change actualAngularOddSecantFrame n (w (t+1))=_
    rw [odd,actual_angular_odd_secant_frame_half_turn]
    rfl
  exact ⟨L,read,any_actual_continuous_quaternion_of_an_odd_stable_angular_frame_changes_sign_after_one_full_turn R SO half L read⟩

#print axioms any_actual_continuous_quaternion_of_an_odd_stable_angular_frame_changes_sign_after_one_full_turn
#print axioms the_actual_normal_and_odd_unit_vector_have_a_nonclosing_quaternion_lift_in_the_same_stable_frame
end
end EMClassification.Tod3.SpinClifford
