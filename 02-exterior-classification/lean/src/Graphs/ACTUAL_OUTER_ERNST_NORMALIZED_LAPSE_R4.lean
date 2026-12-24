import TOD4_GRAPH_ACTUAL_OUTER_NORMALIZED_SAME_LAPSE_R2
import integration_tod3.SpinOuterTrace
import integration_tod3.StationaryManuscriptOperands

/-! Read the distinguished lapse from the original complex Ernst
ordinates, allowing exactly the logarithmic annular error of C30R.
No O(1) bound for the real or imaginary remainder is needed. -/
namespace EMClassification.Tod4
open Set Filter Function EMClassification.Tod3.SpinRigidity
open scoped Topology
noncomputable section

theorem actualGraph_outer_Ernst_normalized_controls_actual_lapse
    (U Φ : ℝ→ℂ) (P b Λ m N : ℝ→ℝ)
    (u : Tendsto (fun r : ℝ=>(r:ℂ)*U r) atTop (𝓝 1))
    (B : ℝ) (cb : ∀ᶠ r in atTop,‖Φ r/U r‖≤B)
    (read : ∀ᶠ r in atTop,P r=(1/U r-1).re ∧ b r= -(1/U r-1).im ∧
      0≤Λ r ∧ (Λ r)^2=(P r)^2+(b r)^2+‖Φ r/U r‖^2-1 ∧
      m r=P r+1-‖Φ r/U r‖^2/2 ∧ Λ r≤N r ∧ N r≤m r) :
    Tendsto (fun r=>N r/r) atTop (𝓝 1) := by
  have inv : Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have J : Tendsto (fun r : ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,Complex.ofRealCLM_apply,Complex.ofReal_zero] using Complex.ofRealCLM.continuous.continuousAt.tendsto.comp inv
  have I : Tendsto (fun r : ℝ=>((r:ℂ)*U r)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def,inv_one] using (continuousAt_inv₀ (one_ne_zero : (1:ℂ)≠0)).tendsto.comp u
  have E : Tendsto (fun r : ℝ=>(1/U r-1)/(r:ℂ)) atTop (𝓝 1) := by
    have Z : Tendsto (fun r : ℝ=>((r:ℂ)*U r)⁻¹-((r⁻¹:ℝ):ℂ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using I.sub J
    apply Z.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r r₁
    have t : (r:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans_le r₁).ne'
    rw [Complex.ofReal_inv]
    by_cases h : U r=0
    · simp [h,div_eq_mul_inv]
    · field_simp [t,h]
  have ER : Tendsto (fun r : ℝ=>((1/U r-1)/(r:ℂ)).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Complex.one_re] using Complex.continuous_re.continuousAt.tendsto.comp E
  have EI : Tendsto (fun r : ℝ=> -((1/U r-1)/(r:ℂ)).im) atTop (𝓝 0) := by
    have T := (Complex.continuous_im.continuousAt.tendsto.comp E).neg
    simpa only [Function.comp_def,Complex.one_im,neg_zero] using T
  have RR : Tendsto (fun r=>P r/r) atTop (𝓝 1) := by
    apply ER.congr'
    filter_upwards [read] with r h
    rw [h.1,Complex.div_ofReal_re]
  have RI : Tendsto (fun r=>b r/r) atTop (𝓝 0) := by
    apply EI.congr'
    filter_upwards [read] with r h
    rw [h.2.1,Complex.div_ofReal_im,neg_div]
  have C : Tendsto (fun r=>‖Φ r/U r‖^2/r) atTop (𝓝 0) := by
    have Ev : ∀ᶠ r in atTop,|‖Φ r/U r‖^2|≤B^2 := cb.mono (fun r h=>by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) h _)
    simpa only [div_eq_mul_inv,mul_comm] using zero_times_bounded inv Ev
  exact (actualGraph_outer_normalized_same_lapse P b (fun r=>‖Φ r/U r‖) Λ m N RR RI C
    (read.mono (fun _ h=>h.2.2))).2.2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_Ernst_normalized_controls_actual_lapse
