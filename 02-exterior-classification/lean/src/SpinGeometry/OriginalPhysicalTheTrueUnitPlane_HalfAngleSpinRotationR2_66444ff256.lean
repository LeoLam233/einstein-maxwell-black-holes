import C30RSeatSpin.OriginalPhysicalTheSameNativeQuaternionFamiliesSelectTheirTrueOverlapPhaseAndForceItsDoublePeriodCocycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The phase of a positively oriented frame overlap is read as its
actual two plane coefficients. Local real readings exist around every
such point. The half-angle uses the original quaternion convention
(the minus sign on the first imaginary component is essential). -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Topology PairedGeometry
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

def actualNativeStableAngleBlock (a b : ℝ) : SpinRealMatrix :=
  !![1,0,0;0,a,-b;0,b,a]

def actualNativeStableHalfAngle (t : ℝ) : NativeSpinQuaternion :=
  (Real.cos (Real.pi*t/2),![-Real.sin (Real.pi*t/2),0,0])

theorem actual_native_stable_half_angle_is_continuous :
    Continuous actualNativeStableHalfAngle := by
  unfold actualNativeStableHalfAngle
  apply Continuous.prodMk
  · fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
      fun_prop

theorem actual_native_stable_half_angle_reads_the_same_orientation_preserving_plane_rotation (t : ℝ) :
    nativeSpinQNorm (actualNativeStableHalfAngle t)=1 ∧
      nativeSpinQMatrix (actualNativeStableHalfAngle t) =
        actualNativeStableAngleBlock (Real.cos (Real.pi*t)) (Real.sin (Real.pi*t)) := by
  let u := Real.pi*t/2
  have eq : Real.pi*t = 2*u := by dsimp [u]; ring
  have sq := Real.sin_sq_add_cos_sq (Real.pi*t/2)
  constructor
  · change (Real.cos u)^2+dot (![-Real.sin u,0,0]) (![-Real.sin u,0,0])=1
    norm_num [dot,Matrix.vecHead,Matrix.vecTail,u]
    nlinarith only [sq]
  · rw [eq,Real.cos_two_mul,Real.sin_two_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [actualNativeStableAngleBlock,actualNativeStableHalfAngle,u,nativeSpinQMatrix,
        nativeSpinQRotate,dot,cross3,Matrix.one_apply,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul] <;>
      nlinarith only [sq]

theorem actual_native_stable_half_angle_composes_in_the_same_physical_normal_axis (s t : ℝ) :
    nativeSpinQProduct (actualNativeStableHalfAngle s) (actualNativeStableHalfAngle t) =
      actualNativeStableHalfAngle (s+t) := by
  have angle : Real.pi*(s+t)/2=Real.pi*s/2+Real.pi*t/2 := by ring
  apply Prod.ext
  · simp [actualNativeStableHalfAngle,nativeSpinQProduct,dot,angle,Real.cos_add,
      Matrix.vecHead,Matrix.vecTail]
  · funext i
    fin_cases i <;> simp [actualNativeStableHalfAngle,nativeSpinQProduct,cross3,angle,Real.sin_add] <;> ring

theorem actual_native_stable_half_angle_owns_its_exact_double_period :
    Function.Periodic actualNativeStableHalfAngle (4:ℝ) := by
  intro t
  have angle : Real.pi*(t+4)/2 = Real.pi*t/2+2*Real.pi := by ring
  simp only [actualNativeStableHalfAngle,angle,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem the_actual_cosine_and_sine_rows_of_one_physical_turn_determine_its_real_phase_modulo_exactly_one_full_turn
    (s t : ℝ) (c : Real.cos (Real.pi*s)=Real.cos (Real.pi*t))
    (d : Real.sin (Real.pi*s)=Real.sin (Real.pi*t)) :
    ∃ k : ℤ,s=t+2*(k:ℝ) := by
  have e : Real.cos (Real.pi*(s-t))=1 := by
    rw [mul_sub,Real.cos_sub,c,d]
    nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*t)]
  obtain ⟨k,h⟩ := (Real.cos_eq_one_iff _).1 e
  refine ⟨k,mul_left_cancel₀ Real.pi_ne_zero ?_⟩
  linarith only [h]

theorem the_two_original_unit_plane_coefficients_have_one_real_angle_reading (a b : ℝ)
    (unit : a^2+b^2=1) :
    ∃ t : ℝ,Real.cos (Real.pi*t)=a ∧ Real.sin (Real.pi*t)=b := by
  let x := Real.arccos a
  have hs : Real.sin x=|b| := by
    rw [show Real.sin x=Real.sin (Real.arccos a) from rfl,Real.sin_arccos,
      show 1-a^2=b^2 by linarith only [unit], Real.sqrt_sq_eq_abs]
  have ca : Real.cos x=a := Real.cos_arccos
    (by nlinarith only [unit,sq_nonneg b,sq_nonneg (a+1)])
    (by nlinarith only [unit,sq_nonneg b,sq_nonneg (a-1)])
  by_cases bp : 0≤b
  · refine ⟨x/Real.pi,?_⟩
    rw [show Real.pi*(x/Real.pi)=x by field_simp [Real.pi_ne_zero],ca,hs,abs_of_nonneg bp]
    exact ⟨rfl,rfl⟩
  · refine ⟨-x/Real.pi,?_⟩
    rw [show Real.pi*(-x/Real.pi)= -x by field_simp [Real.pi_ne_zero],Real.cos_neg,
      Real.sin_neg,ca,hs,abs_of_neg (lt_of_not_ge bp),neg_neg]
    exact ⟨rfl,rfl⟩

theorem the_same_actual_unit_plane_coefficients_have_a_continuous_local_real_phase_with_its_prescribed_start
    {X : Type*} [TopologicalSpace X] (a b : C(X,ℝ)) (unit : ∀ y,a y^2+b y^2=1)
    (x : X) (t₀ : ℝ) (ha : Real.cos (Real.pi*t₀)=a x) (hb : Real.sin (Real.pi*t₀)=b x) :
    ∃ O : Set X,IsOpen O ∧ x∈O ∧
      ∃ t : C(X,ℝ),t x=t₀ ∧ ∀y∈O,Real.cos (Real.pi*t y)=a y ∧ Real.sin (Real.pi*t y)=b y := by
  let p (y : X) := a y*a x+b y*b x
  let q (y : X) := b y*a x-a y*b x
  have pc : Continuous p := (a.continuous.mul continuous_const).add (b.continuous.mul continuous_const)
  have qc : Continuous q := (b.continuous.mul continuous_const).sub (a.continuous.mul continuous_const)
  have pp (y : X) : p y^2+q y^2=1 := by
    calc
      _=(a y^2+b y^2)*(a x^2+b x^2) := by unfold p q; ring
      _=_ := by rw [unit y,unit x,one_mul]
  let O : Set X := p ⁻¹' Ioi 0
  have op : IsOpen O := isOpen_Ioi.preimage pc
  have own : x∈O := by
    change 0<p x
    unfold p
    nlinarith only [unit x]
  let t : C(X,ℝ) := ⟨fun y=>t₀+Real.arcsin (q y)/Real.pi,
    continuous_const.add ((Real.continuous_arcsin.comp qc).div_const _)⟩
  refine ⟨O,op,own,t,?_ ,?_⟩
  · have zero : q x=0 := by dsimp [q]; ring
    change t₀+Real.arcsin (q x)/Real.pi=t₀
    rw [zero,Real.arcsin_zero,zero_div,add_zero]
  · intro y hy
    have py : 0<p y := hy
    have qs : Real.sin (Real.arcsin (q y))=q y :=
      Real.sin_arcsin (by nlinarith only [pp y,sq_nonneg (p y),sq_nonneg (q y+1)])
        (by nlinarith only [pp y,sq_nonneg (p y),sq_nonneg (q y-1)])
    have ps : Real.cos (Real.arcsin (q y))=p y := by
      rw [Real.cos_arcsin,show 1-(q y)^2=(p y)^2 by linarith only [pp y],
        Real.sqrt_sq_eq_abs,abs_of_pos py]
    have turn : Real.pi*t y=Real.pi*t₀+Real.arcsin (q y) := by
      change Real.pi*(t₀+Real.arcsin (q y)/Real.pi)=_
      field_simp [Real.pi_ne_zero]
    rw [turn,Real.cos_add,Real.sin_add,ha,hb,qs,ps]
    constructor
    · calc
        _=a y*(a x^2+b x^2) := by unfold p q; ring
        _=_ := by rw [unit,mul_one]
    · calc
        _=b y*(a x^2+b x^2) := by unfold p q; ring
        _=_ := by rw [unit,mul_one]

#print axioms actual_native_stable_half_angle_reads_the_same_orientation_preserving_plane_rotation
#print axioms the_actual_cosine_and_sine_rows_of_one_physical_turn_determine_its_real_phase_modulo_exactly_one_full_turn
#print axioms the_same_actual_unit_plane_coefficients_have_a_continuous_local_real_phase_with_its_prescribed_start
end
end EMClassification.Tod3.SpinClifford
