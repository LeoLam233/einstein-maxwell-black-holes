import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_GSS_UNIFORM_FROM_EXACT_JET_R2
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Center at the value and slope of the same scalar, before identifying
the physical slope through the Jacobi and null-pair equations. -/
theorem horizon_actual_original_longitudinal_scalar_pays_a_uniform_centered_quadratic_remainder_with_its_own_slope
    (g d J:ℝ→ℝ) (R C:ℝ) (hR:0≤R) (hC:0≤C)
    (hg:ContinuousOn g (Icc 0 R)) (hd:ContinuousOn d (Icc 0 R))
    (hJ:ContinuousOn J (Icc 0 R))
    (h₁:∀ t∈Ioo (0:ℝ) R,HasDerivAt g (d t) t)
    (h₂:∀ t∈Ioo (0:ℝ) R,HasDerivAt d (J t) t)
    (hBound:∀ t∈Icc (0:ℝ) R,|J t|≤C) :
    ∀ r∈Icc (0:ℝ) R,|g r-g 0-d 0*r|≤C*r^2 := by
  let F:ℝ→ℝ:=(g-fun _:ℝ => g 0)-fun t:ℝ => d 0*t
  let D:ℝ→ℝ:=d-fun _:ℝ => d 0
  have hF:ContinuousOn F (Icc 0 R):=(hg.sub continuousOn_const).sub
    (continuousOn_const.mul continuousOn_id)
  have hD:ContinuousOn D (Icc 0 R):=hd.sub continuousOn_const
  have hFd(t:ℝ)(ht:t∈Ioo (0:ℝ) R):HasDerivAt F (D t) t:=by
    have hk:HasDerivAt (fun s:ℝ => d 0*s) (d 0) t:=by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (d 0)
    simpa only [F,D,Pi.sub_apply,sub_zero] using (((h₁ t ht).sub (hasDerivAt_const t (g 0))).sub hk)
  have hDd(t:ℝ)(ht:t∈Ioo (0:ℝ) R):HasDerivAt D (J t) t:=by
    simpa only [D,Pi.sub_apply,sub_zero] using (h₂ t ht).sub (hasDerivAt_const t (d 0))
  have h:=horizon_original_tube_gss_uniform_from_exact_radial_jet F D J R C 0 0 hR hC hF hD hJ hFd hDd hBound
    (by simp [F]) (by simp [D])
  intro r hr
  simpa only [F,Pi.sub_apply,mul_zero,zero_mul,add_zero] using h r hr

end
end EMClassification
#print axioms EMClassification.horizon_actual_original_longitudinal_scalar_pays_a_uniform_centered_quadratic_remainder_with_its_own_slope
