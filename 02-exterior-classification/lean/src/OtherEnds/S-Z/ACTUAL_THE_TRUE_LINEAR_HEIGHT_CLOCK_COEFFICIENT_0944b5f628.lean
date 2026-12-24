import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_LONGITUDINAL_CLOCK_GERMS_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- It is unnecessary to postulate a differentiable choice of the
coefficient of K in the disk-time column. Test both columns by the
fixed dual at time zero, where its denominator is exactly one. The
quotient is genuinely differentiable, and it is also the mixed metric
slot by the true unit pairing all along the zero-height time line. -/
theorem horizon_actual_longitudinal_metric_height_derivative_from_a_true_radical_line_and_a_unit_pair_only
    (G:Cov2) (Ψ:E→SpaceTimeModel) (x n s:E) (K:ℝ→SpaceTimeModel) (dK:SpaceTimeModel) (κ c:ℝ)
    (hG:MetricJetAt G (Ψ x)) (hDet:(G (Ψ x)).det≠0)
    (hSym:∀ u v,chartB G (Ψ x) u v=chartB G (Ψ x) v u)
    (hΨ:ContDiffAt ℝ (1+1) Ψ x) (hK:HasDerivAt K dK 0)
    (hJ0:fderiv ℝ Ψ x s=c • K 0)
    (hJ:∀ᶠ t:ℝ in 𝓝 0,∃ z:ℝ,fderiv ℝ Ψ (x+t • s) s=z • K t)
    (hPair:∀ᶠ t:ℝ in 𝓝 0,chartB G (Ψ (x+t • s)) (fderiv ℝ Ψ (x+t • s) n) (K t)=1)
    (hPar:dK+chartGamma G (Ψ x) (fderiv ℝ Ψ x s) (K 0)=κ • K 0) :
    immersionDM G Ψ x n s s = -2*c*κ := by
  let p:=fun t:ℝ => x+t • s
  let J:=fun t:ℝ => fderiv ℝ Ψ (p t) s
  let l:=chartB G (Ψ x) (fderiv ℝ Ψ x n)
  let a:=fun t:ℝ => l (J t)/l (K t)
  have hp0:p 0=x:=by simp only [p,zero_smul,add_zero]
  have hl:l (K 0)=1:=by simpa only [zero_smul,add_zero] using hPair.self_of_nhds
  have hD:DifferentiableAt ℝ (fderiv ℝ Ψ) x:=(hΨ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hp:HasDerivAt p s 0:=by simpa only [p,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const s).const_add x
  have hA₀:=hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hDJ:DifferentiableAt ℝ J 0:=(hA₀.clm_apply (hasDerivAt_const (0:ℝ) s)).differentiableAt
  have hnum:DifferentiableAt ℝ (fun t:ℝ => l (J t)) 0:=l.differentiableAt.comp 0 hDJ
  have hden:DifferentiableAt ℝ (fun t:ℝ => l (K t)) 0:=l.differentiableAt.comp 0 hK.differentiableAt
  have hn:l (K 0)≠0:=hl.trans_ne one_ne_zero
  have ha:DifferentiableAt ℝ a 0:=hnum.div hden hn
  have hNear:∀ᶠ t in 𝓝 (0:ℝ),l (K t)≠0:=hden.continuousAt.eventually_ne hn
  have ht:∀ᶠ t in 𝓝 (0:ℝ),J t=a t • K t:=by
    filter_upwards [hJ,hNear] with t ht hk
    obtain ⟨v,hv⟩:=ht
    have hj:J t=v • K t:=hv
    have he:a t=v:=by
      change l (J t)/l (K t)=v
      rw [hj,l.map_smul,smul_eq_mul]
      exact mul_div_cancel_right₀ v hk
    exact he.symm ▸ hj
  have hc:∀ᶠ t in 𝓝 (0:ℝ),immersionMetric G Ψ (p t) n s=a t:=by
    filter_upwards [ht,hPair] with t ht hp'
    change (chartB G (Ψ (p t)) (fderiv ℝ Ψ (p t) n)) (J t)=a t
    rw [ht,map_smul,smul_eq_mul]
    exact (congrArg (fun v:ℝ => a t*v) hp').trans (mul_one _)
  have h0:a 0=c:=by
    change l (fderiv ℝ Ψ (p 0) s)/l (K 0)=c
    rw [hp0,hJ0,l.map_smul,smul_eq_mul,hl,mul_one,div_one]
  have h:=horizon_actual_tube_linear_longitudinal_from_same_clock_germs G Ψ x n s K a (deriv a 0) κ dK hG hDet hSym hΨ ha.hasDerivAt hK ht hc hl hPar
  exact h0 ▸ h

end
end EMClassification
#print axioms EMClassification.horizon_actual_longitudinal_metric_height_derivative_from_a_true_radical_line_and_a_unit_pair_only
