import TOD4_SCHAUDER_NEWTON_ACTUAL_POLAR_POLE_R7
import TOD4_SCHAUDER_NEWTON_ACTUAL_ANNULUS_R6
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_DERIVATIVE_R4

/-! The cost of the precise annulus where two truncated Newton
principal values have different centers, with the true Haar
density. No constant term is discarded at infinity by fiat. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def graphNewtonShellPrice (a b : ℝ) (x : SpaceModel) : ℝ :=
  (graphNewtonAnnulus a b).indicator (fun y=>‖y‖^(-3:ℝ)) x

theorem actualNewton_shell_rpow_integral (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    Integrable (graphNewtonShellPrice a b) (volume : Measure SpaceModel) ∧
      (∫ x,graphNewtonShellPrice a b x)=(4*Real.pi)*Real.log (b/a) := by
  let A := graphNewtonAnnulus a b
  let F := graphNewtonShellPrice a b
  have hA : MeasurableSet A := (graphNewtonAnnulus_compact a b).measurableSet
  have hB := ha.trans_le hab
  have hC : ContinuousOn (fun x : SpaceModel=>‖x‖^(-3:ℝ)) A := by
    intro x hx
    have hQ : 0<‖x‖ := ha.trans_le hx.1
    exact (continuous_norm.continuousAt.rpow_const (Or.inl hQ.ne')).continuousWithinAt
  have I : Integrable F volume := (integrable_indicator_iff hA).mpr (hC.integrableOn_compact
    (graphNewtonAnnulus_compact a b))
  refine ⟨I,?_⟩
  rw [actualGraphPolar_integral_three _ I]
  have hR (v : GraphUnitSphere) :
      (∫ r in Ioi (0:ℝ),r^2*F (r • v.val))=Real.log (b/a) := by
    have hV : ‖v.val‖=1 := by simpa only [mem_sphere,dist_zero_right] using v.property
    have P (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
        r^2*F (r • v.val)=(Icc a b).indicator (fun s=>s⁻¹) r := by
      have hN : ‖r • v.val‖=r := by rw [norm_smul,hV,mul_one,Real.norm_eq_abs,abs_of_pos hr]
      have hM : r • v.val∈A ↔ r∈Icc a b := by
        change (a≤‖r • v.val‖ ∧ ‖r • v.val‖≤b)↔r∈Icc a b
        rw [hN]
        rfl
      change r^2*A.indicator (fun y=>‖y‖^(-3:ℝ)) (r • v.val) = _
      by_cases m : r∈Icc a b
      · rw [indicator_of_mem (hM.mpr m),indicator_of_mem m,hN,Real.rpow_neg hr.le]
        norm_num
        field_simp
      · rw [indicator_of_notMem (hM.not.mpr m),indicator_of_notMem m,mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi P,setIntegral_indicator measurableSet_Icc]
    have hSub : Icc a b⊆Ioi (0:ℝ) := fun r hr=>ha.trans_le hr.1
    rw [inter_eq_right.mpr hSub,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha hB]
  simp_rw [hR]
  rw [integral_const,actualNewton_sphere_area,smul_eq_mul]

theorem actualNewton_shell_uniform_shift_price (R s : ℝ) (hs : 0≤s) (hR : s<R) :
    (∫ x,graphNewtonShellPrice (R-s) (R+s) x)≤(4*Real.pi)*(2*s/(R-s)) := by
  have ha : 0<R-s := sub_pos.mpr hR
  have hab : R-s≤R+s := by linarith only [hs]
  have hb : 0<R+s := ha.trans_le hab
  have he : (R+s)/(R-s)-1=2*s/(R-s) := by field_simp; ring
  rw [(actualNewton_shell_rpow_integral (R-s) (R+s) ha hab).2,←he]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) (by positivity)

theorem actualNewton_ball_center_sdiff_in_shell (x y p : SpaceModel) (R s : ℝ)
    (hStep : ‖x-y‖≤s) (hPx : p∈closedBall x R) (hPy : p∉closedBall y R) :
    p-x∈graphNewtonAnnulus (R-s) (R+s) := by
  have hX : ‖p-x‖≤R := by simpa only [mem_closedBall,dist_eq_norm] using hPx
  have hY : R<‖p-y‖ := by simpa only [mem_closedBall,dist_eq_norm,not_le] using hPy
  have hB : ‖p-y‖≤‖p-x‖+‖x-y‖ := by
    have h := norm_add_le (p-x) (x-y)
    rwa [sub_add_sub_cancel] at h
  have hs : 0≤s := (norm_nonneg _).trans hStep
  exact ⟨by linarith only [hY,hB,hStep],by linarith only [hX,hs]⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_shell_rpow_integral
#print axioms EMClassification.Tod4.actualNewton_shell_uniform_shift_price
#print axioms EMClassification.Tod4.actualNewton_ball_center_sdiff_in_shell
