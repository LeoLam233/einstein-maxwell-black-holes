import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_KERNEL_R5
import integration_tod3.RestNewtonActualRadialMoments

/-! Square integrability of the actual original shift forcing
majorant, with the manuscript's logarithm and the true 3D Haar
density. The price is independent of the truncation radius. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open Tod3.RestNewton
open scoped Topology
noncomputable section

def actualOuterGraphShiftL2Majorant (x : SpaceModel) : ℝ :=
  ({x : SpaceModel | 1<‖x‖}).indicator (fun x=>‖x‖^(-2:ℝ)*Real.log ‖x‖) x

theorem actualOuter_shift_log_squared_decay_on_same_rays (r : ℝ) (R : 1≤r) :
    (r^(-2:ℝ)*Real.log r)^2≤16*r^(-(7/2):ℝ) := by
  have r₀ : 0<r := zero_lt_one.trans_le R
  have u : 0<r^(1/4:ℝ) := Real.rpow_pos_of_pos r₀ _
  have log : Real.log r≤4*r^(1/4:ℝ) := by
    have H := Real.log_le_sub_one_of_pos u
    rw [Real.log_rpow r₀] at H
    linarith only [H]
  have L : 0≤Real.log r := Real.log_nonneg R
  have P := pow_le_pow_left₀ L log 2
  have E : (r^(1/4:ℝ))^2=r^(1/2:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul r₀.le]
    norm_num
  have D : (r^(-2:ℝ))^2=r^(-4:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul r₀.le]
    norm_num
  rw [mul_pow,E] at P
  calc
    _=(r^(-2:ℝ))^2*(Real.log r)^2 := mul_pow _ _ _
    _≤(r^(-2:ℝ))^2*(16*r^(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (by norm_num at P; exact P) (sq_nonneg _)
    _=16*r^(-(7/2):ℝ) := by
      rw [D,←mul_assoc,mul_comm (r^(-4:ℝ)) 16,mul_assoc,←Real.rpow_add r₀]
      norm_num

theorem actualOuter_same_physical_logarithmic_shift_has_uniform_square_budget :
    MemLp actualOuterGraphShiftL2Majorant 2 (volume : Measure SpaceModel) ∧
    (∫ x,(actualOuterGraphShiftL2Majorant x)^2)≤128*Real.pi := by
  let G := actualOuterGraphShiftL2Majorant
  let P := fun x : SpaceModel =>actualRestRadialTail 1 (-(7/2):ℝ) ‖x‖
  obtain ⟨PI,exactP⟩ := actual_rest_true_radial_power_tail_integrable 1 (-(7/2):ℝ) one_pos (by norm_num)
  have gm : Measurable G :=
    ((measurable_norm.pow_const _).mul (Real.measurable_log.comp measurable_norm)).indicator
      (measurableSet_lt measurable_const measurable_norm)
  have pt (x : SpaceModel) : (G x)^2≤16*P x := by
    by_cases X : 1<‖x‖
    · unfold G actualOuterGraphShiftL2Majorant P actualRestRadialTail
      rw [indicator_of_mem (show x∈{x : SpaceModel | 1<‖x‖} from X),
        indicator_of_mem (show ‖x‖∈Ioi (1:ℝ) from X)]
      exact actualOuter_shift_log_squared_decay_on_same_rays ‖x‖ X.le
    · unfold G actualOuterGraphShiftL2Majorant P actualRestRadialTail
      rw [indicator_of_notMem (show x∉{x : SpaceModel | 1<‖x‖} from X),
        indicator_of_notMem (show ‖x‖∉Ioi (1:ℝ) from X)]
      simp
  have gI : Integrable (fun x=>(G x)^2) (volume : Measure SpaceModel) := by
    refine (PI.const_mul 16).mono' (gm.pow_const 2).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pt x)
  refine ⟨(memLp_two_iff_integrable_sq gm.aestronglyMeasurable).2 gI,?_⟩
  have P0 := integral_mono gI (PI.const_mul 16) pt
  rw [integral_const_mul,exactP] at P0
  norm_num at P0
  linarith only [P0]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuter_shift_log_squared_decay_on_same_rays
#print axioms EMClassification.Tod4.actualOuter_same_physical_logarithmic_shift_has_uniform_square_budget
