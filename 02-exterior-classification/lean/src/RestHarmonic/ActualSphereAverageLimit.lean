import integration_tod3.RecoveryActualGreenOuterSphere
import integration_tod3.RestActualPhysicalMonopoleRays

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

theorem rest_actual_uniform_limit_from_all_moving_indices
    {Y : Type*} [Nonempty Y] (f : ℝ→Y→ℝ) (c : ℝ)
    (h : ∀ y : ℝ→Y,Tendsto (fun r=>f r (y r)) atTop (𝓝 c))
    (ε : ℝ) (ε0 : 0<ε) :
    ∀ᶠ r in atTop,∀ y : Y,|f r y-c|<ε := by
  classical
  let y₀ : Y := Classical.choice inferInstance
  let move (r : ℝ) : Y := if H : ∃ y : Y,ε≤|f r y-c| then H.choose else y₀
  have E := Metric.tendsto_nhds.1 (h move) ε ε0
  filter_upwards [E] with r hr
  intro y
  by_contra! T
  have H : ∃ y : Y,ε≤|f r y-c| := ⟨y,T⟩
  change dist (f r (move r)) c<ε at hr
  rw [Real.dist_eq,show move r=H.choose from dite_eq_left H] at hr
  exact (not_le_of_gt hr) H.choose_spec

def restActualSphereNormalizedAverage (f : GraphUnitSphere→ℝ) : ℝ :=
  (∫ n : GraphUnitSphere,f n ∂(volume : Measure SpaceModel).toSphere)/(4*Real.pi)

theorem rest_actual_sphere_average_limit_from_all_moving_directions
    (f : ℝ→GraphUnitSphere→ℝ) (c : ℝ)
    (h : ∀ n : ℝ→GraphUnitSphere,Tendsto (fun r=>f r (n r)) atTop (𝓝 c))
    (hf : ∀ᶠ r in atTop,Integrable (f r) (volume : Measure SpaceModel).toSphere) :
    Tendsto (fun r=>restActualSphereNormalizedAverage (f r)) atTop (𝓝 c) := by
  let ν := (volume : Measure SpaceModel).toSphere
  let a := 4*Real.pi
  have a0 : 0<a := mul_pos (by norm_num) Real.pi_pos
  have A : ν.real univ=a := actualNewton_sphere_area
  have n : ‖endUnitAxis (0:Ix3)‖=1 := Recovery.actual_recovery_end_axis_norm _
  let : Nonempty GraphUnitSphere := ⟨⟨endUnitAxis 0,mem_sphere.mpr (by rw [dist_zero_right,n])⟩⟩
  apply Metric.tendsto_nhds.2
  intro ε ε0
  have E := rest_actual_uniform_limit_from_all_moving_indices f c h (ε/2) (half_pos ε0)
  filter_upwards [E,hf] with r hr rint
  let D := fun n : GraphUnitSphere=>f r n-c
  have Di : Integrable D ν := rint.sub (integrable_const _)
  have T : |∫ n,D n ∂ν|≤a*(ε/2) := calc
    _≤∫ n,|D n| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) D
    _≤∫ _ : GraphUnitSphere,ε/2 ∂ν :=
      integral_mono_ae Di.abs (integrable_const _) (Eventually.of_forall (fun n=>(hr n).le))
    _=_ := by rw [integral_const,A,smul_eq_mul]
  have g : restActualSphereNormalizedAverage (f r)-c=(∫ n,D n ∂ν)/a := by
    unfold restActualSphereNormalizedAverage D
    rw [integral_sub rint (integrable_const _),integral_const,A,smul_eq_mul]
    change (∫ n,f r n ∂ν)/a-c=((∫ n,f r n ∂ν)-a*c)/a
    field_simp [a0.ne']
  rw [Real.dist_eq,g,abs_div,abs_of_pos a0]
  exact ((div_le_iff₀ a0).2 (T.trans_eq (mul_comm _ _))).trans_lt (half_lt_self ε0)

#print axioms rest_actual_uniform_limit_from_all_moving_indices
#print axioms rest_actual_sphere_average_limit_from_all_moving_directions
end
end EMClassification.Tod3.RestHarmonic