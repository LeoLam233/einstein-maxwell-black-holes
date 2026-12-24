import integration_tod3.SpinActualPhysicalCutoffGradient
import integration_tod3.PairedFluxActualOriginalHalfGlobalSwitch

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

theorem actual_spin_the_real_selected_side_linear_normal_flux_lets_smooth_interior_cutoffs_cross_every_compact_seam_without_an_assumed_Stokes_boundary_term
    {M:Type*} [MeasurableSpace M] (μ:Measure M) (s a J g:M→ℝ)
    (ai:Integrable a μ) (gi:Integrable g μ) (g0:∀x,0≤g x)
    (away:∀x,s x≤0→a x=0) (tangent:∀x,0≤s x→s x≤2→|J x|≤g x*s x)
    (sm:Measurable s) (jm:AEStronglyMeasurable J μ):
    let δ:=fun n:ℕ=>1/((n:ℝ)+1)
    (∀n:ℕ,(∫x,(1-actualSpinSmoothTailCutoff (δ n) (s x))*a x-actualSpinTailCutoffSlope (δ n) (s x)*J x ∂μ)=0)→
      (∫x,a x ∂μ)=0:=by
  intro δ tests
  obtain ⟨B,bp,bound⟩:=actual_smoothTransition_deriv_uniform
  have dp (n:ℕ):0<δ n:=by dsimp [δ];positivity
  have d1 (n:ℕ):δ n≤1:=by change 1/((n:ℝ)+1)≤1;rw [div_le_one₀ (by positivity)];linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have dz:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let T:=fun n x=>(1-actualSpinSmoothTailCutoff (δ n) (s x))*a x-actualSpinTailCutoffSlope (δ n) (s x)*J x
  have meas (n:ℕ):AEStronglyMeasurable (T n) μ:=by
    have h:Continuous (actualSpinTailCutoffSlope (δ n)):=by
      have st:ContDiff ℝ ∞ Real.smoothTransition:=Real.smoothTransition.contDiff
      have ds:Continuous (deriv Real.smoothTransition):=st.continuous_deriv (by simp)
      exact ((ds.comp ((continuous_id.sub continuous_const).div_const (δ n))).neg).div_const _
    have c:Measurable (fun x=>actualSpinSmoothTailCutoff (δ n) (s x)):=(actual_spin_smooth_tail_cutoff_profile _).continuous.measurable.comp sm
    exact ((aestronglyMeasurable_const.sub c.aestronglyMeasurable).mul ai.aestronglyMeasurable).sub (((h.measurable.comp sm).aestronglyMeasurable).mul jm)
  have maj:Integrable (fun x=>|a x|+(2*B)*g x) μ:=ai.abs.add (gi.const_mul _)
  have dom (n:ℕ) (x:M):‖T n x‖≤|a x|+(2*B)*g x:=by
    have ra:=actual_spin_smooth_tail_cutoff_reads (δ n) (s x) (dp n)
    have h1:|(1-actualSpinSmoothTailCutoff (δ n) (s x))*a x|≤|a x|:=by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ra.2.1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ra.1)
    have h2:|actualSpinTailCutoffSlope (δ n) (s x)*J x|≤(2*B)*g x:=by
      by_cases off:s x<δ n ∨ 2*δ n<s x
      · rw [actual_spin_tail_cutoff_slope_has_exact_support _ _ (dp n) off,zero_mul,abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) bp) (g0 x)
      · have lo:δ n≤s x:=le_of_not_gt (fun b=>off (Or.inl b))
        have hi:s x≤2*δ n:=le_of_not_gt (fun b=>off (Or.inr b))
        have js:|J x|≤g x*(2*δ n):=(tangent x ((dp n).le.trans lo) (hi.trans (by linarith only [d1 n]))).trans (mul_le_mul_of_nonneg_left hi (g0 x))
        have bd:|actualSpinTailCutoffSlope (δ n) (s x)|≤B/δ n:=by
          unfold actualSpinTailCutoffSlope
          rw [abs_div,abs_neg,abs_of_pos (dp n)]
          exact div_le_div_of_nonneg_right (bound _) (dp n).le
        rw [abs_mul]
        refine (mul_le_mul bd js (abs_nonneg _) (div_nonneg bp (dp n).le)).trans_eq ?_
        field_simp [ne_of_gt (dp n)]
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have pt (x:M):Tendsto (fun n=>T n x) atTop (𝓝 (a x)):=by
    by_cases xp:0<s x
    · apply tendsto_const_nhds.congr'
      filter_upwards [dz.eventually_lt_const (half_pos xp)] with n small
      have q:2*δ n<s x:=by linarith only [small]
      dsimp only [T]
      rw [(actual_spin_smooth_tail_cutoff_reads _ _ (dp n)).2.2.2 q.le,actual_spin_tail_cutoff_slope_has_exact_support _ _ (dp n) (Or.inr q),sub_zero,one_mul,zero_mul,sub_zero]
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall (fun n=>by have b:=le_of_not_gt xp;have z:=b.trans_lt (dp n);dsimp only [T];rw [away x b,mul_zero,actual_spin_tail_cutoff_slope_has_exact_support _ _ (dp n) (Or.inl z),zero_mul,sub_zero])
  have result:=tendsto_integral_of_dominated_convergence (fun x=>|a x|+(2*B)*g x) meas maj (fun n=>ae_of_all μ (dom n)) (ae_of_all μ pt)
  have zero:(fun n=>∫x,T n x ∂μ)=fun _:ℕ=>(0:ℝ):=funext tests
  rw [zero] at result
  exact tendsto_nhds_unique result tendsto_const_nhds

#print axioms actual_spin_the_real_selected_side_linear_normal_flux_lets_smooth_interior_cutoffs_cross_every_compact_seam_without_an_assumed_Stokes_boundary_term
end
end EMClassification.Tod3.SpinEnd