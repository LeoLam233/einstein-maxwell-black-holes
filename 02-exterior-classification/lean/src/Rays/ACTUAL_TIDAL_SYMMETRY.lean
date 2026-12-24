import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Function Filter
open scoped Topology
namespace EMClassification.MetricConnectionAt
variable {G : Cov2} {x : SpaceTimeModel} (h : MetricConnectionAt G x)
    (hn : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)

include h hn

theorem torsion_deriv (d u v : SpaceTimeModel) :
    fderiv ℝ (chartGamma G) x d u v = fderiv ℝ (chartGamma G) x d v u := by
  let c := fun t : ℝ => x + t • d
  have h0 : c 0 = x := by simp [c]
  have hc : HasDerivAt c d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hm : Tendsto c (𝓝 0) (𝓝 x) := h0 ▸ hc.continuousAt.tendsto
  have he : (fun s => chartGamma G (c s) u v) =ᶠ[𝓝 (0:ℝ)]
      (fun s => chartGamma G (c s) v u) := (hm.eventually hn).mono fun _ hy => hy.torsion _ _
  have h₁ := h.gamma_deriv hc h0 (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  have h₂ := h.gamma_deriv hc h0 (hasDerivAt_const (0:ℝ) v) (hasDerivAt_const (0:ℝ) u)
  simp only [map_zero,zero_apply,add_zero] at h₁ h₂
  exact h₁.unique (h₂.congr_of_eventuallyEq he)

theorem first_bianchi (u v w : SpaceTimeModel) :
    chartR G x u v w + chartR G x v w u + chartR G x w u v = 0 := by
  unfold chartR
  rw [h.torsion_deriv hn u w v,h.torsion_deriv hn v w u,h.torsion_deriv hn w u v,
    h.torsion w v,h.torsion w u,h.torsion u v]
  abel

theorem tidal_symm (k u v : SpaceTimeModel) :
    chartB G x u (chartR G x v k k) = chartB G x v (chartR G x u k k) := by
  have h₁ := h.skew hn v k u k
  have h₂ := h.skew hn u k v k
  have h₃ := h.perp hn u v k
  have h₄ := congrArg (fun z => chartB G x k z) (h.first_bianchi hn v k u)
  have h₅ : chartR G x k u v = -chartR G x u k v := by unfold chartR;abel
  simp only [map_add,map_zero,h₅,map_neg] at h₄
  rw [h.symm _ k] at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

end EMClassification.MetricConnectionAt
#print axioms EMClassification.MetricConnectionAt.torsion_deriv
#print axioms EMClassification.MetricConnectionAt.first_bianchi
#print axioms EMClassification.MetricConnectionAt.tidal_symm
