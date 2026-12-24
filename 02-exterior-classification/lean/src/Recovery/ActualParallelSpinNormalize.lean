import integration_tod3.SpinActualNativeParallelSpinCoframe
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The conjugated nonzero parallel spinor gives a unit one, with the
same genuine transitions. The normalizing scalar has zero derivative
along all true coordinate directions, rather than being assumed a
new geometric constant. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeNormalizeSpinor (z : SpaceModel→Spin) (x : SpaceModel) : Spin :=
  (((Real.sqrt (sqSpin (z x)))⁻¹ : ℝ):ℂ) • z x

theorem actual_native_real_smul_spin_square (a : ℝ) (z : Spin) :
    sqSpin ((a:ℂ) • z)=a^2*sqSpin z := by
  spin_components

theorem actual_native_normalized_spin_unit
    (z : SpaceModel→Spin) (x : SpaceModel) (pos : 0<sqSpin (z x)) :
    sqSpin (actualNativeNormalizeSpinor z x)=1 := by
  rw [actualNativeNormalizeSpinor,actual_native_real_smul_spin_square,inv_pow,Real.sq_sqrt pos.le,
    inv_mul_cancel₀ pos.ne']

theorem actual_native_parallel_spin_square_gradient
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (D : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (P : ∀ i,actualNativeSpinCov h i z x=0) :
    HasFDerivAt (fun y=>sqSpin (z y)) (0:SpaceModel→L[ℝ]ℝ) x := by
  let K := fun a=>fderiv ℝ (fun y=>z y a) x
  obtain ⟨dd,R⟩ := actual_sqSpin_fderiv z x K (fun a=>(D a).hasFDerivAt)
  have E (i : Ix3) : fderiv ℝ (fun y=>sqSpin (z y)) x (endUnitAxis i)=0 := by
    rw [R]
    let a := actualNativeSpinFrameGamma h x i
    let A := writtenSpinConnection a (z x)
    have S := actual_written_spin_connection_skew a (z x) (z x)
    have hS : hRe (z x) A=hRe A (z x) := by unfold hRe; ring
    have Z : hRe A (z x)=0 := by
      change hRe A (z x)= -hRe (z x) A at S
      linarith only [S,hS]
    have F : (fun m=>K m (endUnitAxis i))= -A := by
      have p := P i
      change (fun m=>K m (endUnitAxis i))+A=0 at p
      exact eq_neg_of_add_eq_zero_left p
    rw [F]
    have N : hRe (-A) (z x)= -hRe A (z x) := by unfold hRe; simp only [Pi.neg_apply,Complex.neg_re,Complex.neg_im]; ring
    rw [N,Z,neg_zero,mul_zero]
  have zero : fderiv ℝ (fun y=>sqSpin (z y)) x=0 := by
    apply ContinuousLinearMap.ext
    intro v
    conv_lhs => rw [←sum_smul_endUnitAxis v,map_sum]
    simp only [map_smul,E,smul_zero,Finset.sum_const_zero,zero_apply]
  simpa only [zero] using dd.hasFDerivAt

theorem actual_native_normalized_parallel_spin
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (D : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (P : ∀ i,actualNativeSpinCov h i z x=0) (pos : 0<sqSpin (z x)) (i : Ix3) :
    actualNativeSpinCov h i (actualNativeNormalizeSpinor z) x=0 := by
  let c : SpaceModel→ℝ := fun y=>(Real.sqrt (sqSpin (z y)))⁻¹
  have d := actual_native_parallel_spin_square_gradient h z x D P
  have cs := d.sqrt pos.ne'
  have L : HasFDerivAt c (0:SpaceModel→L[ℝ]ℝ) x := by
    have S : HasFDerivAt (fun y=>Real.sqrt (sqSpin (z y))) (0:SpaceModel→L[ℝ]ℝ) x := by
      simpa only [smul_zero] using cs
    have T := (hasDerivAt_inv (Real.sqrt_pos_of_pos pos).ne').hasFDerivAt.comp x S
    simpa only [Function.comp_def,ContinuousLinearMap.comp_zero] using T
  have N : actualNativeSpinPartial i (actualNativeNormalizeSpinor z) x=
      (c x:ℂ) • actualNativeSpinPartial i z x := by
    funext m
    have Hd := ((Complex.ofRealCLM.hasFDerivAt.comp x L).mul (D m).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>(c y:ℂ)*z y m) x (endUnitAxis i)=
      (c x:ℂ)*fderiv ℝ (fun y=>z y m) x (endUnitAxis i)
    change fderiv ℝ (fun y=>(c y:ℂ)*z y m) x=_ at Hd
    rw [Hd]
    simp
  have NC : ∀ a, writtenSpinConnection a (actualNativeNormalizeSpinor z x)=
      (c x:ℂ) • writtenSpinConnection a (z x) := by
    intro a
    funext j
    fin_cases j <;> apply Complex.ext <;>
      simp only [actualNativeNormalizeSpinor,writtenSpinConnection,c] <;> spin_components
  rw [actualNativeSpinCov,N,NC,←smul_add]
  change (c x:ℂ) • actualNativeSpinCov h i z x=0
  rw [P i,smul_zero]

theorem actual_native_spin_normalize_respects_transition
    (s : NativeSpinQuaternion) (hs : nativeSpinQNorm s=1)
    (z w : SpaceModel→Spin) (x y : SpaceModel)
    (T : z x=nativeSpinQAction s (w y)) :
    actualNativeNormalizeSpinor z x=nativeSpinQAction s (actualNativeNormalizeSpinor w y) := by
  have M : sqSpin (z x)=sqSpin (w y) := by
    rw [←actual_native_quaternion_norm_same_spin,←actual_native_quaternion_norm_same_spin,
      T,actual_native_quaternion_left_action_same_spin,actual_spin_quaternion_norm_product,hs,one_mul]
  unfold actualNativeNormalizeSpinor
  rw [M,T]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp only [nativeSpinQAction] <;> spin_components

theorem actual_native_normalized_spin_smooth (Ω : Set SpaceModel) (z : SpaceModel→Spin)
    (Z : ∀ i,ContDiffOn ℝ ∞ (fun y=>z y i) Ω) (P : ∀ x∈Ω,0<sqSpin (z x)) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun x=>actualNativeNormalizeSpinor z x a) Ω := by
  have R (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>(z y j).re) Ω :=
    Complex.reCLM.contDiff.comp_contDiffOn (Z j)
  have I (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>(z y j).im) Ω :=
    Complex.imCLM.contDiff.comp_contDiffOn (Z j)
  have C : ContDiffOn ℝ ∞ (fun y=>sqSpin (z y)) Ω :=
    ((((R 0).mul (R 0)).add ((I 0).mul (I 0))).add (((R 1).mul (R 1)).add ((I 1).mul (I 1))))
  have S := C.sqrt (fun x hx=>(P x hx).ne')
  have D := S.inv (fun x hx=>(Real.sqrt_pos_of_pos (P x hx)).ne')
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn D).mul (Z a)

#print axioms actual_native_normalized_spin_smooth
#print axioms actual_native_normalized_spin_unit
#print axioms actual_native_parallel_spin_square_gradient
#print axioms actual_native_normalized_parallel_spin
#print axioms actual_native_spin_normalize_respects_transition
end
end EMClassification.Tod3.SpinClifford
