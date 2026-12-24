import integration_tod3.RecoveryActualParallelSpinNormalize

/-! To glue the genuine local nonzero parallel spinors on nested
finite regions, normalize their norm and fix the same base value by
the real quaternionic commutant. This operation respects the actual
Spin(3) transition, not only a trivialized scalar equation. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry
open scoped ContDiff
noncomputable section

def actualSpinChargeConjugation (z : Spin) : Spin :=
  ![-star (z 1),star (z 0)]

def actualSpinAlignReference (a z : Spin) : Spin :=
  star (a 0) • z-a 1 • actualSpinChargeConjugation z

theorem actual_spin_align_ref_at_base (a : Spin) (h : sqSpin a=1) :
    actualSpinAlignReference a a=nativeSpinReference := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [actualSpinAlignReference,actualSpinChargeConjugation,nativeSpinReference] <;> spin_components
  · unfold sqSpin hRe at h
    linarith only [h]

theorem actual_spin_align_reference_norm (a z : Spin) :
    sqSpin (actualSpinAlignReference a z)=sqSpin a*sqSpin z := by
  unfold actualSpinAlignReference actualSpinChargeConjugation
  spin_components

theorem actual_spin_align_commutes_with_native_transition (s : NativeSpinQuaternion) (a z : Spin) :
    actualSpinAlignReference a (nativeSpinQAction s z)=nativeSpinQAction s (actualSpinAlignReference a z) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [actualSpinAlignReference,actualSpinChargeConjugation,nativeSpinQAction] <;> spin_components

theorem actual_spin_align_commutes_with_written_connection (s : Tangent) (a z : Spin) :
    actualSpinAlignReference a (writtenSpinConnection s z)=
      writtenSpinConnection s (actualSpinAlignReference a z) := by
  rw [←actual_native_spin_connection_quaternion_action,←actual_native_spin_connection_quaternion_action,
    actual_spin_align_commutes_with_native_transition]

theorem actual_spin_alignment_smooth (a : Spin) (z : SpaceModel→Spin)
    (Ω : Set SpaceModel) (Z : ∀ i,ContDiffOn ℝ ∞ (fun x=>z x i) Ω) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun x=>actualSpinAlignReference a (z x) i) Ω := by
  have Q (i : Fin 2) : ContDiffOn ℝ ∞ (fun x=>star (z x i)) Ω :=
    Complex.conjLIE.toContinuousLinearMap.contDiff.comp_contDiffOn (Z i)
  fin_cases i
  · exact ((contDiffOn_const.mul (Z 0)).sub (contDiffOn_const.mul (Q 1).neg))
  · exact ((contDiffOn_const.mul (Z 1)).sub (contDiffOn_const.mul (Q 0)))

theorem actual_spin_alignment_exact_axis_derivative (a : Spin) (z : SpaceModel→Spin)
    (x : SpaceModel) (D : ∀ m,DifferentiableAt ℝ (fun y=>z y m) x) (i : Ix3) :
    actualNativeSpinPartial i (fun y=>actualSpinAlignReference a (z y)) x=
      actualSpinAlignReference a (actualNativeSpinPartial i z x) := by
  let d (m : Fin 2) := fderiv ℝ (fun y=>z y m) x
  have Z (m : Fin 2) : HasFDerivAt (fun y=>z y m) (d m) x := (D m).hasFDerivAt
  let C := Complex.conjLIE.toContinuousLinearMap
  have S (m : Fin 2) : HasFDerivAt (fun y=>star (z y m)) (C.comp (d m)) x :=
    C.hasFDerivAt.comp x (Z m)
  funext m
  fin_cases m
  · have B := ((Z 0).const_mul (star (a 0))).sub ((S 1).neg.const_mul (a 1))
    change HasFDerivAt (fun y=>actualSpinAlignReference a (z y) 0) _ x at B
    change fderiv ℝ (fun y=>actualSpinAlignReference a (z y) 0) x (endUnitAxis i)=
      star (a 0)*d 0 (endUnitAxis i)-a 1*(-star (d 1 (endUnitAxis i)))
    rw [B.fderiv]
    rfl
  · have B := ((Z 1).const_mul (star (a 0))).sub ((S 0).const_mul (a 1))
    change HasFDerivAt (fun y=>actualSpinAlignReference a (z y) 1) _ x at B
    change fderiv ℝ (fun y=>actualSpinAlignReference a (z y) 1) x (endUnitAxis i)=
      star (a 0)*d 1 (endUnitAxis i)-a 1*star (d 0 (endUnitAxis i))
    rw [B.fderiv]
    rfl

theorem actual_spin_align_add (a u v : Spin) :
    actualSpinAlignReference a (u+v)=actualSpinAlignReference a u+actualSpinAlignReference a v := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [actualSpinAlignReference,actualSpinChargeConjugation] <;> spin_components

theorem actual_spin_align_preserves_parallel (h : SpatialCov2) (z : SpaceModel→Spin) (a : Spin)
    (x : SpaceModel) (D : ∀ m,DifferentiableAt ℝ (fun y=>z y m) x) (i : Ix3)
    (P : actualNativeSpinCov h i z x=0) :
    actualNativeSpinCov h i (fun y=>actualSpinAlignReference a (z y)) x=0 := by
  unfold actualNativeSpinCov at P ⊢
  rw [actual_spin_alignment_exact_axis_derivative a z x D i,
    ←actual_spin_align_commutes_with_written_connection,←actual_spin_align_add,P]
  funext j
  fin_cases j <;> simp [actualSpinAlignReference,actualSpinChargeConjugation]

#print axioms actual_spin_align_ref_at_base
#print axioms actual_spin_align_reference_norm
#print axioms actual_spin_align_commutes_with_native_transition
#print axioms actual_spin_align_preserves_parallel
end
end EMClassification.Tod3.SpinClifford
