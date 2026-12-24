import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Approach either actual pole through genuine physical sphere
points. This is an original sphere curve (not a parameter
substitution into the singular written polar chart). -/
namespace EMClassification.KNConverse
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem kn_actual_native_direction_axial_height_abs_le_one (n:KNUnitDirection) :
    |n.val 2|≤1 := by
  have K := n.property
  unfold spatialDot at K
  rw [Fin.sum_univ_three] at K
  by_contra! H
  have J : 0<(|n.val 2|-1)*(|n.val 2|+1) :=
    mul_pos (sub_pos.mpr H) (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
  have A:=sq_abs (n.val 2)
  nlinarith only [K,J,A,sq_nonneg (n.val 0),sq_nonneg (n.val 1)]

def knActualNativeFillPoleCurve (n:KNUnitDirection) (h:|n.val 2|=1) (t:ℝ) :
    KNUnitDirection := by
  refine ⟨![Real.sin t,0,Real.cos t*n.val 2],?_⟩
  have N : (n.val 2)^2=1 := by rw [←sq_abs,h,one_pow]
  unfold spatialDot
  rw [Fin.sum_univ_three]
  change (Real.sin t)*(Real.sin t)+0*0+(Real.cos t*n.val 2)*(Real.cos t*n.val 2)=1
  have P : (Real.cos t*n.val 2)*(Real.cos t*n.val 2)=(Real.cos t)^2 := by
    calc
      _=(Real.cos t)^2*(n.val 2)^2:=by ring
      _=_:=by rw [N,mul_one]
  rw [P]
  nlinarith only [Real.sin_sq_add_cos_sq t]

theorem kn_actual_native_fill_pole_curve_reads_original_base_continuously
    (n:KNUnitDirection) (h:|n.val 2|=1) :
    Continuous (knActualNativeFillPoleCurve n h) ∧
    knActualNativeFillPoleCurve n h 0=n ∧
    ∀t∈Ioo (0:ℝ) Real.pi,|(knActualNativeFillPoleCurve n h t).val 2|<1 := by
  have N : (n.val 2)^2=1 := by rw [←sq_abs,h,one_pow]
  have K:=n.property
  unfold spatialDot at K
  rw [Fin.sum_univ_three] at K
  have h0:n.val 0=0 := by nlinarith only [K,N,sq_nonneg (n.val 0),sq_nonneg (n.val 1)]
  have h1:n.val 1=0 := by nlinarith only [K,N,sq_nonneg (n.val 0),sq_nonneg (n.val 1)]
  constructor
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_sin
    · exact continuous_const
    · exact Real.continuous_cos.mul continuous_const
  · constructor
    · apply Subtype.ext
      funext i
      fin_cases i <;> simp [knActualNativeFillPoleCurve,h0,h1]
    · intro t T
      change |Real.cos t*n.val 2|<1
      rw [abs_mul,h,mul_one]
      by_contra! B
      have A : 0≤(|Real.cos t|-1)*(|Real.cos t|+1) :=
        mul_nonneg (sub_nonneg.mpr B) (add_nonneg (abs_nonneg _) zero_le_one)
      have S := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi T.1 T.2)
      nlinarith only [Real.sin_sq_add_cos_sq t,A,S,sq_abs (Real.cos t)]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_direction_axial_height_abs_le_one
#print axioms EMClassification.KNConverse.kn_actual_native_fill_pole_curve_reads_original_base_continuously
