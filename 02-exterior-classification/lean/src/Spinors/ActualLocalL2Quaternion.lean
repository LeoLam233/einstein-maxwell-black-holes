import integration_tod3.SpinActualNativeCubeL2Transport
import integration_tod3.SpinActualNativeQuaternionTransition

/-! Constant Spin rotations preserve the ordinary real-coordinate
local L² input of the native regularity theorem. The matrix
acts on the actual two-component spinor, not an auxiliary norm. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

theorem actual_native_spin_localL2_quaternion_action
    {U : Set SpaceModel} {u : SpaceModel→Spin} (H : ActualNativeSpinLocalL2 U u)
    (q : NativeSpinQuaternion) :
    ActualNativeSpinLocalL2 U (fun y=>nativeSpinQAction q (u y)) := by
  let μ := (MeasureTheory.volume : Measure SpaceModel).restrict U
  let r (a : Fin 2) (y : SpaceModel) := (u y a).re
  let j (a : Fin 2) (y : SpaceModel) := (u y a).im
  have R (a : Fin 2) : MemLp (r a) 2 μ := H.1 a
  have J (a : Fin 2) : MemLp (j a) 2 μ := H.2 a
  have c (s : ℝ) (w : SpaceModel→ℝ) (W : MemLp w 2 μ) : MemLp (fun y=>s*w y) 2 μ :=
    W.const_smul s
  have r0 :
    (fun y=>(nativeSpinQAction q (u y) 0).re)=
    (fun y=>q.1*r 0 y-q.2 2*j 0 y+q.2 1*r 1 y-q.2 0*j 1 y) := by
    funext y
    unfold r j nativeSpinQAction
    spin_components
  have j0 :
    (fun y=>(nativeSpinQAction q (u y) 0).im)=
    (fun y=>q.1*j 0 y+q.2 2*r 0 y+q.2 1*j 1 y+q.2 0*r 1 y) := by
    funext y
    unfold r j nativeSpinQAction
    spin_components
  have r1 :
    (fun y=>(nativeSpinQAction q (u y) 1).re)=
    (fun y=> -q.2 1*r 0 y-q.2 0*j 0 y+q.1*r 1 y+q.2 2*j 1 y) := by
    funext y
    unfold r j nativeSpinQAction
    spin_components
  have j1 :
    (fun y=>(nativeSpinQAction q (u y) 1).im)=
    (fun y=> -q.2 1*j 0 y+q.2 0*r 0 y+q.1*j 1 y-q.2 2*r 1 y) := by
    funext y
    unfold r j nativeSpinQAction
    spin_components
  constructor
  · intro a
    fin_cases a
    · change MemLp (fun y=>(nativeSpinQAction q (u y) 0).re) 2 μ
      rw [r0]
      exact (((c _ _ (R 0)).sub (c _ _ (J 0))).add (c _ _ (R 1))).sub (c _ _ (J 1))
    · change MemLp (fun y=>(nativeSpinQAction q (u y) 1).re) 2 μ
      rw [r1]
      exact (((c _ _ (R 0)).sub (c _ _ (J 0))).add (c _ _ (R 1))).add (c _ _ (J 1))
  · intro a
    fin_cases a
    · change MemLp (fun y=>(nativeSpinQAction q (u y) 0).im) 2 μ
      rw [j0]
      exact (((c _ _ (J 0)).add (c _ _ (R 0))).add (c _ _ (J 1))).add (c _ _ (R 1))
    · change MemLp (fun y=>(nativeSpinQAction q (u y) 1).im) 2 μ
      rw [j1]
      exact (((c _ _ (J 0)).add (c _ _ (R 0))).add (c _ _ (J 1))).sub (c _ _ (R 1))

#print axioms actual_native_spin_localL2_quaternion_action
end
end EMClassification.Tod3.SpinClifford