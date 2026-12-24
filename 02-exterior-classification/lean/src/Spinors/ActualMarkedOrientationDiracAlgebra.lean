import integration_tod3.SpinActualMarkedGlobalDirac

/-! A negative-handed spatial coordinate chart does not change
the elliptic Dirac problem. The marked frame is its genuine
orientation correction D. In dimension three σD is a rotation
with an explicit constant Spin lift; Dirac changes by σ and
unitary conjugation, so its zero equation is the same one. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

def actualSpinSignQuaternion (σ : ℝ) : NativeSpinQuaternion :=
  if σ=1 then actualSpinCoverCenter 0 else actualSpinCoverCenter 1

theorem actual_spin_sign_quaternion_reads_oriented_rotation (σ : ℝ) (hs : σ=1 ∨ σ= -1) :
    nativeSpinQNorm (actualSpinSignQuaternion σ)=1 ∧
      nativeSpinQMatrix (actualSpinSignQuaternion σ)=σ • actualSpinFrameOrientation σ := by
  rcases hs with h|h
  · subst σ
    rw [actualSpinSignQuaternion,ite_eq_left rfl]
    refine ⟨(actual_spin_Cayley_centers_are_real_lifts 0).1,?_⟩
    rw [(actual_spin_Cayley_centers_are_real_lifts 0).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [actualSpinFrameOrientation,actualSpinCoverDiagonal,actualSpinCoverDiagSlots,Matrix.diagonal_apply]
  · subst σ
    have j : (-1:ℝ)≠1 := by norm_num
    rw [actualSpinSignQuaternion,ite_eq_right j]
    refine ⟨(actual_spin_Cayley_centers_are_real_lifts 1).1,?_⟩
    rw [(actual_spin_Cayley_centers_are_real_lifts 1).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [actualSpinFrameOrientation,actualSpinCoverDiagonal,actualSpinCoverDiagSlots,Matrix.diagonal_apply]

theorem actual_spin_constant_orientation_connection_action
    (σ : ℝ) (hs : σ=1 ∨ σ= -1) (C : SpinRealMatrix) (u : Spin) :
    let D := actualSpinFrameOrientation σ
    let L := actualSpinSignQuaternion σ
    writtenSpinConnection (actualSpinSkewCoefficients (D*C*D)) (nativeSpinQAction L u)=
      nativeSpinQAction L (writtenSpinConnection (actualSpinSkewCoefficients C) u) := by
  have slot (a b : Ix3) :
      (actualSpinFrameOrientation σ*C*actualSpinFrameOrientation σ) a b=
        (if a=0 then σ else 1)*C a b*(if b=0 then σ else 1) := by
    simp [actualSpinFrameOrientation,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rcases hs with h|h <;> subst σ <;> dsimp only <;>
    norm_num [actualSpinSkewCoefficients,slot,actualSpinSignQuaternion] <;>
    funext a <;> fin_cases a <;> apply Complex.ext <;>
    simp only [actualSpinCoverCenter,nativeSpinQAction,writtenSpinConnection] <;> spin_components

theorem actual_spin_constant_orientation_Clifford_action
    (σ : ℝ) (hs : σ=1 ∨ σ= -1) (v : Tangent) (u : Spin) :
    let D := actualSpinFrameOrientation σ
    let L := actualSpinSignQuaternion σ
    clV (D.mulVec v) (nativeSpinQAction L u)=σ • nativeSpinQAction L (clV v u) := by
  let D := actualSpinFrameOrientation σ
  let L := actualSpinSignQuaternion σ
  obtain ⟨LU,LR⟩ := actual_spin_sign_quaternion_reads_oriented_rotation σ hs
  have V : nativeSpinQRotate L v=σ • D.mulVec v := by
    rw [actual_native_quaternion_rotation_mulVec,show nativeSpinQMatrix L=σ • D from LR,Matrix.smul_mulVec]
  have E := actual_spin_unit_quaternion_intertwines L LU v u
  rw [V] at E
  have e : clV (σ • D.mulVec v) (nativeSpinQAction L u)=
      σ • clV (D.mulVec v) (nativeSpinQAction L u) :=
    map_smul (actualNativeCliffordOnVector (nativeSpinQAction L u)) σ _
  have h : σ*σ=1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  change clV (D.mulVec v) (nativeSpinQAction L u)=σ • nativeSpinQAction L (clV v u)
  rw [E,e,smul_smul,h,one_smul]

theorem actual_native_constant_orientation_spin_partial
    (L : NativeSpinQuaternion) (u : SpaceModel→Spin) (x : SpaceModel) (i : Ix3)
    (ud : ∀ a,DifferentiableAt ℝ (fun y=>u y a) x) :
    actualNativeSpinPartial i (fun y=>nativeSpinQAction L (u y)) x=
      nativeSpinQAction L (actualNativeSpinPartial i u x) := by
  have D : actualNativeQuaternionPartial (fun _=>L) x i=0 := by
    apply Prod.ext
    · change normCutSpatialPartial (fun _=>L.1) x i=0
      rw [normCutSpatialPartial,(hasFDerivAt_const L.1 x).fderiv]
      rfl
    · funext a
      change normCutSpatialPartial (fun _=>L.2 a) x i=0
      rw [normCutSpatialPartial,(hasFDerivAt_const (L.2 a) x).fderiv]
      rfl
  rw [actual_native_spin_quaternion_action_axis_leibniz (fun _=>L) u x i
    (differentiableAt_const _) (fun _=>differentiableAt_const _) ud,D]
  have E : nativeSpinQAction 0 (u x)=0 := by
    funext a
    fin_cases a <;> simp [nativeSpinQAction,clV]
  rw [E,zero_add]

#print axioms actual_spin_sign_quaternion_reads_oriented_rotation
#print axioms actual_spin_constant_orientation_connection_action
#print axioms actual_spin_constant_orientation_Clifford_action
#print axioms actual_native_constant_orientation_spin_partial
end
end EMClassification.Tod3.SpinClifford