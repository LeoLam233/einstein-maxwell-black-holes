import C30RSeatEndsEachOfTheTwoActualMixedOriginalRindlerEndsAndAnyOfItsAlreadySelectedPhysicalCapScreensPayBothTrueInstalledPowerBarriersAndTheFullFirstJetOfTheVerySameSwitchR2
namespace EMClassification.C30RSeatEnds
open Set Filter Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "V₃" => ℝ×(ℝ×ℝ)

private theorem originalScaledClockRadius:
    Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝 (0:ℝ)):=by
  apply Metric.tendsto_nhds.mpr
  intro δ hp
  filter_upwards [eventually_gt_atTop (-Real.log δ)] with x hx
  rw [Real.dist_eq,sub_zero,abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_lt_exp.mpr (by linarith : -x<Real.log δ)).trans_eq (Real.exp_log hp)

/-- A genuinely unbounded affine clock cannot change the coefficient of the cap:
the estimate is joint over all physical heights and material marks. -/
theorem the_registered_potential_trace_on_the_actual_ordinary_clock_zero_section_is_the_uniform_Gaussian_trace_without_any_affine_time_bound
    {C X:Type*}(J:ℝ→ℝ×C→X)(a:X→V₃)(κ:ℝ)(kp:0<κ)(tr saved:C→V₃)
    (price:∀e>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀v y,dist (a (J r (v,y))) (tr y)<e)
    (cut:ℝ→C→X)(l:ℝ)
    (same:∀s>l,∀y,cut s y=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
    (fixed:∀y,Tendsto (fun s=>a (cut s y)) atTop (𝓝 (saved y))):tr=saved:=by
  have small:Tendsto (fun s:ℝ=>(κ/2)*(Real.exp (-s))^2) atTop (𝓝 (0:ℝ)):=by
    simpa only [zero_pow (by decide : 2≠0),mul_zero] using (tendsto_const_nhds (x:=κ/2)).mul (originalScaledClockRadius.pow 2)
  funext y
  apply tendsto_nhds_unique _ (fixed y)
  apply Metric.tendsto_nhds.mpr
  intro ε εp
  obtain ⟨d,dp,est⟩:=price ε εp
  filter_upwards [eventually_gt_atTop l,small (gt_mem_nhds dp)] with s sl sd
  rw [same s sl y]
  exact est _ ⟨mul_pos (by linarith) (sq_pos_of_pos (Real.exp_pos _)),sd⟩ _ y

/-- This uses the positive diagonal, without requiring, or adding, a physical
point at the missing corner; both coefficients come from the same signed receipt. -/
theorem the_registered_potential_trace_on_the_actual_mixed_clock_zero_section_is_the_original_positive_diagonal_limit_on_that_very_same_angle
    {C X:Type*}(G:ℝ→C→X)(a:X→V₃)(tr saved:C→V₃)
    (lim:∀y,Tendsto (fun r=>a (G r y)) (𝓝[>] (0:ℝ)) (𝓝 (tr y)))
    (cut:ℝ→C→X)(l:ℝ)(same:∀s>l,∀y,cut s y=G (Real.exp (-s)) y)
    (fixed:∀y,Tendsto (fun s=>a (cut s y)) atTop (𝓝 (saved y))):tr=saved:=by
  have d:Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝[>] (0:ℝ)):=
    tendsto_nhdsWithin_iff.mpr ⟨originalScaledClockRadius,Eventually.of_forall (fun x=>Real.exp_pos (-x))⟩
  funext y
  apply tendsto_nhds_unique _ (fixed y)
  apply ((lim y).comp d).congr'
  filter_upwards [eventually_gt_atTop l] with s hs
  change a (G (Real.exp (-s)) y)=a (cut s y)
  rw [same s hs y]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_registered_potential_trace_on_the_actual_ordinary_clock_zero_section_is_the_uniform_Gaussian_trace_without_any_affine_time_bound
#print axioms EMClassification.C30RSeatEnds.the_registered_potential_trace_on_the_actual_mixed_clock_zero_section_is_the_original_positive_diagonal_limit_on_that_very_same_angle
