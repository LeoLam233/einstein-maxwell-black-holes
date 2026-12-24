import integration_tod3.SpinActualNativeCayleySmooth
import integration_tod3.SpinActualNativeCayleyFourPatch

/-! A smooth local lift exists for any genuine oriented orthonormal
frame overlap, with no exclusion of half turns. The four actual
Cayley charts select a patch at the base point, then the
quaternion product returns the lift of the very same R. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry Filter
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_spin_quaternion_norm_product (q s : NativeSpinQuaternion) :
    nativeSpinQNorm (nativeSpinQProduct q s)=nativeSpinQNorm q*nativeSpinQNorm s := by
  unfold nativeSpinQNorm nativeSpinQProduct cross3
  spin_components

theorem actual_spin_quaternion_left_product_smooth
    (c : NativeSpinQuaternion) (q : E→NativeSpinQuaternion) (x : E)
    (qs : ContDiffAt ℝ ∞ (fun y=>(q y).1) x)
    (qv : ∀ i,ContDiffAt ℝ ∞ (fun y=>(q y).2 i) x) :
    let p := fun y=>nativeSpinQProduct c (q y)
    ContDiffAt ℝ ∞ (fun y=>(p y).1) x ∧
      ∀ i,ContDiffAt ℝ ∞ (fun y=>(p y).2 i) x := by
  dsimp only
  constructor
  · change ContDiffAt ℝ ∞ (fun y=>c.1*(q y).1-
      (c.2 0*(q y).2 0+c.2 1*(q y).2 1+c.2 2*(q y).2 2)) x
    exact (contDiffAt_const.mul qs).sub
      (((contDiffAt_const.mul (qv 0)).add (contDiffAt_const.mul (qv 1))).add
        (contDiffAt_const.mul (qv 2)))
  · intro i
    have A (j : Ix3) : ContDiffAt ℝ ∞ (fun y=>c.1*(q y).2 j+(q y).1*c.2 j) x :=
      (contDiffAt_const.mul (qv j)).add (qs.mul contDiffAt_const)
    have C (j : Ix3) : ContDiffAt ℝ ∞ (fun y=>cross3 c.2 (q y).2 j) x := by
      fin_cases j
      · exact (contDiffAt_const.mul (qv 2)).sub (contDiffAt_const.mul (qv 1))
      · exact (contDiffAt_const.mul (qv 0)).sub (contDiffAt_const.mul (qv 2))
      · exact (contDiffAt_const.mul (qv 1)).sub (contDiffAt_const.mul (qv 0))
    exact (A i).sub (C i)

theorem actual_spin_local_lift_for_every_oriented_frame_overlap
    (R : E→SpinRealMatrix) (x : E)
    (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>R y i j) x)
    (O : ∀ᶠ y in 𝓝 x,(R y).transpose*R y=1)
    (oriented : (R x).det=1) :
    ∃ q : E→NativeSpinQuaternion,ContDiffAt ℝ ∞ (fun y=>(q y).1) x ∧
      (∀ i,ContDiffAt ℝ ∞ (fun y=>(q y).2 i) x) ∧
      ∀ᶠ y in 𝓝 x,nativeSpinQNorm (q y)=1 ∧ nativeSpinQMatrix (q y)=R y := by
  obtain ⟨k,U⟩ := actual_spin_any_oriented_frame_has_Cayley_patch (R x) O.self_of_nhds oriented
  let A := actualSpinCoverDiagonal k
  let c := actualSpinCoverCenter k
  have C : nativeSpinQNorm c=1 ∧ nativeSpinQMatrix c=A :=
    actual_spin_Cayley_centers_are_real_lifts k
  have G : A.transpose*A=1 := by
    rw [←C.2,actual_c30r_spin_quaternion_matrix_real_frame,C.1,one_pow,one_smul]
  have S : A.transpose=A := by
    unfold A actualSpinCoverDiagonal
    ext i j
    rw [Matrix.transpose_apply]
    by_cases h : i=j
    · subst j
      rfl
    · simp [h,Ne.symm h]
  have AA : A*A=1 := by simpa only [S] using G
  have PP := actual_spin_real_matrix_product_smooth (fun _ : E=>A) R x (fun _ _=>contDiffAt_const) D
  have o : ∀ᶠ y in 𝓝 x,(A*R y).transpose*(A*R y)=1 := O.mono (fun y Y=>by
    calc
      _=(R y).transpose*(A.transpose*A)*(R y) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _=_ := by rw [G,Matrix.mul_one,Y])
  obtain ⟨q,qs,qv,qJ⟩ := actual_spin_smooth_lift_on_same_overlap (fun y=>A*R y) x PP o U
  have sm := actual_spin_quaternion_left_product_smooth c q x qs qv
  refine ⟨(fun y=>nativeSpinQProduct c (q y)),sm.1,sm.2,?_⟩
  filter_upwards [qJ] with y Y
  constructor
  · rw [actual_spin_quaternion_norm_product,C.1,Y.1,one_mul]
  · rw [actual_spin_quaternion_real_rotation_composes,C.2,Y.2,←Matrix.mul_assoc,AA,Matrix.one_mul]

#print axioms actual_spin_quaternion_norm_product
#print axioms actual_spin_local_lift_for_every_oriented_frame_overlap
end
end EMClassification.Tod3.SpinClifford
