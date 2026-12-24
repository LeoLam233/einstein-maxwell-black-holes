import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_TRANSFER_R2

/-! Convert convergence of each original Newton Hessian slot to
strong L² using its common physical r⁻³ far tail. The same
square-integrable majorant covers the pointwise limit. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualNewton_shared_radial_tail_strong_L2
    (u : ℕ→SpaceModel→ℝ) (U : SpaceModel→ℝ) (T B C : ℝ)
    (hT : 0<T) (hB : 0≤B) (hC : 0≤C)
    (mu : ∀ n,Measurable (u n)) (mU : Measurable U)
    (pt : ∀ x,Tendsto (fun n=>u n x) atTop (𝓝 (U x)))
    (sup : ∀ n x,|u n x|≤B)
    (far : ∀ n x,T<‖x‖→|u n x|≤C*(‖x‖^3)⁻¹) :
    (∀ n,Integrable (fun x=>(u n x-U x)^2) volume) ∧
      Tendsto (fun n=>∫ x,(u n x-U x)^2) atTop (𝓝 0) := by
  let A := closedBall (0:SpaceModel) T
  let dom := fun x : SpaceModel=>A.indicator (fun _=>4*B^2) x+
    4*C^2*(Ioi T).indicator (fun r=>((r^3)⁻¹)^2) ‖x‖
  have domI : Integrable dom volume :=
    ((integrable_indicator_iff measurableSet_closedBall).2
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))).add
      ((actualNewton_far_squared_radial_exact T hT).const_mul _)
  have uSup (x : SpaceModel) : |U x|≤B := le_of_tendsto ((pt x).abs)
    (Eventually.of_forall (fun n=>sup n x))
  have uFar (x : SpaceModel) (hx : T<‖x‖) : |U x|≤C*(‖x‖^3)⁻¹ := le_of_tendsto ((pt x).abs)
    (Eventually.of_forall (fun n=>far n x hx))
  have sM (n : ℕ) : Measurable (fun x=>(u n x-U x)^2) := ((mu n).sub mU).pow_const _
  have dB (n : ℕ) (x : SpaceModel) : ‖(u n x-U x)^2‖≤dom x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x∈A
    · have h : ‖x‖≤T := by simpa only [A,mem_closedBall,dist_zero_right] using hx
      have H := (abs_sub (u n x) (U x)).trans (add_le_add (sup n x) (uSup x))
      have R := (sq_le_sq₀ (abs_nonneg _) (add_nonneg hB hB)).2 H
      rw [sq_abs] at R
      simp only [dom,indicator_of_mem hx,indicator_of_notMem (show ‖x‖∉Ioi T from h.not_gt),
        mul_zero,add_zero]
      exact R.trans_eq (by ring)
    · have h : T<‖x‖ := by simpa only [A,mem_closedBall,dist_zero_right,not_le] using hx
      let D := C*(‖x‖^3)⁻¹
      have hD : 0≤D := mul_nonneg hC (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
      have H := (abs_sub (u n x) (U x)).trans (add_le_add (far n x h) (uFar x h))
      have R := (sq_le_sq₀ (abs_nonneg _) (add_nonneg hD hD)).2 H
      rw [sq_abs] at R
      simp only [dom,indicator_of_notMem hx,indicator_of_mem (show ‖x‖∈Ioi T from h),zero_add]
      exact R.trans_eq (by ring)
  refine ⟨fun n=>domI.mono' (sM n).aestronglyMeasurable (Eventually.of_forall (dB n)),?_⟩
  have hLim (x : SpaceModel) : Tendsto (fun n=>(u n x-U x)^2) atTop (𝓝 (0:ℝ)) := by
    have A : Tendsto (fun _ : ℕ=>U x) atTop (𝓝 (U x)) := tendsto_const_nhds
    simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0)] using ((pt x).sub A).pow 2
  have V := tendsto_integral_of_dominated_convergence dom (fun n=>(sM n).aestronglyMeasurable)
    domI (fun n=>Eventually.of_forall (dB n)) (Eventually.of_forall hLim)
  simpa only [integral_zero] using V

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_shared_radial_tail_strong_L2
