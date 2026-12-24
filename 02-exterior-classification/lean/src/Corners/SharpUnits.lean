import C30RSeat03AFCollar
import integration_tod3.RestActualOriginalGraphTimeShear

open Set Filter Function Metric Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
open Tod3.RestHarmonic Tod3.StationaryTransform
noncomputable section

/-- Old coordinate length per new coordinate length, at the normalized positive
parameter s: this is exactly 1/sqrt(A∞), not a free rescaling. -/
def c30rAFSharpLengthUnit (s : ℝ) : ℝ := (s*(1+s)/2)^(1/3:ℝ)/s

theorem c30r_real_sharp_length_unit_is_actual_normalizer
    (s : ℝ) (h : 0<s) (h1 : s≤1) :
    1≤c30rAFSharpLengthUnit s ∧ c30rAFSharpLengthUnit s≤1/s ∧
    c30rAFSharpLengthUnit s ^ 2 * (s^2*(s*(1+s)/2)^(-(2/3):ℝ))=1 := by
  let L := s*(1+s)/2
  have Lp : 0<L := by dsimp only [L];positivity
  have le1 : L≤1 := by
    dsimp only [L]; nlinarith only [h,h1,mul_nonneg h.le (sub_nonneg.mpr h1)]
  have cube : s^3≤L := by
    have a : s^3≤s^2 := pow_succ s 2 ▸ mul_le_of_le_one_right (sq_nonneg _) h1
    have b : s^2≤L := by dsimp only [L];nlinarith only [mul_nonneg h.le (sub_nonneg.mpr h1)]
    exact a.trans b
  have cs : (s^3)^(1/3:ℝ)=s := by
    rw [←Real.rpow_natCast,←Real.rpow_mul h.le]
    norm_num
  have small : s≤L^(1/3:ℝ) := cs ▸ Real.rpow_le_rpow (by positivity) cube (by norm_num)
  have big : L^(1/3:ℝ)≤1 := Real.rpow_le_one Lp.le le1 (by norm_num)
  have sq : (L^(1/3:ℝ))^2=L^(2/3:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul Lp.le]; norm_num
  change 1≤L^(1/3:ℝ)/s ∧ L^(1/3:ℝ)/s≤1/s ∧
    (L^(1/3:ℝ)/s)^2*(s^2*L^(-(2/3):ℝ))=1
  refine ⟨(one_le_div h).mpr small,div_le_div_of_nonneg_right big h.le,?_⟩
  rw [div_pow,sq,Real.rpow_neg Lp.le]
  field_simp [h.ne',(Real.rpow_pos_of_pos Lp (2/3:ℝ)).ne']

/-- The physical log/r² mixed-row weight is nonincreasing under the true
outer dilations once the reference sphere has log r≥1. -/
theorem c30r_large_cartesian_log_shift_not_increased_by_actual_dilation
    (a : ℝ) (ha : 1≤a) (x : SpaceModel) (hx : Real.exp 1<‖x‖) :
    ‖x‖≤‖a • x‖ ∧ actualOuterGraphShiftL2Majorant (a • x)≤actualOuterGraphShiftL2Majorant x := by
  have ap := zero_lt_one.trans_le ha
  have r1 : 1<‖x‖ := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans_lt hx
  have rp := zero_lt_one.trans r1
  have lg : 1≤Real.log ‖x‖ := by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hx.le
  have eq : ‖a • x‖=a*‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap]
  have rr : ‖x‖≤‖a • x‖ := by rw [eq];exact le_mul_of_one_le_left rp.le ha
  have w (y : SpaceModel) (hy : 1<‖y‖) : actualOuterGraphShiftL2Majorant y=Real.log ‖y‖/(‖y‖^2) := by
    rw [actualOuterGraphShiftL2Majorant,indicator_of_mem (show y∈{y : SpaceModel | 1<‖y‖} from hy),
      Real.rpow_neg (norm_nonneg _)]
    norm_num [div_eq_mul_inv,mul_comm]
  have loga := Real.log_le_sub_one_of_pos ap
  have aa : 0≤a^2-1 := by nlinarith only [ha,sq_nonneg (a-1)]
  have la : Real.log a≤a^2-1 := by nlinarith only [loga,ha,sq_nonneg (a-1)]
  have ll : Real.log a+Real.log ‖x‖≤a^2*Real.log ‖x‖ := by
    nlinarith only [la,mul_nonneg aa (sub_nonneg.mpr lg)]
  refine ⟨rr,?_⟩
  rw [w _ (r1.trans_le rr),w _ r1,eq,Real.log_mul ap.ne' rp.ne',mul_pow]
  rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right (sq_pos_of_pos rp)]
  exact (div_le_iff₀ (sq_pos_of_pos ap)).mpr (by simpa only [mul_comm] using ll)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_real_sharp_length_unit_is_actual_normalizer
#print axioms EMClassification.Tod4.c30r_large_cartesian_log_shift_not_increased_by_actual_dilation
