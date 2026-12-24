import TOD6_HORIZON_GENERATOR_RADIAL_PARALLEL_CROSS_DERIVATIVE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_RADIAL_PARALLEL_FACTOR

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The commutation is performed on the fixed two-parameter surface
(s,v) ↦ F₀(s,vb), with b fixed. One must not assert that K is parallel
in a fixed screen direction on an entire screen disk. -/
theorem horizon_original_screen_tube_longitudinal_parallel_fixed_ray
    (G : Cov2) (j K : ℝ × ℝ → SpaceTimeModel) (s₀ κ : ℝ)
    (hJet : ∀ r ∈ Icc (0:ℝ) 1, ∀ᶠ y in 𝓝 (j (s₀,r)), MetricConnectionAt G y)
    (hJ : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (1+1) j (s₀,r))
    (hK : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (1+1) K (s₀,r))
    (hPar : ∀ r ∈ Icc (0:ℝ) 1,
      (fun y => normCutPullNabla G j K y (0,1)) =ᶠ[𝓝 (s₀,r)] 0)
    (hCurv : ∀ r ∈ Icc (0:ℝ) 1, chartR G (j (s₀,r))
      (fderiv ℝ j (s₀,r) (0,1)) (fderiv ℝ j (s₀,r) (1,0)) (K (s₀,r)) = 0)
    (hW : ∀ r ∈ Icc (0:ℝ) 1,
      DifferentiableAt ℝ (fun y => normCutPullNabla G j K y (1,0)) (s₀,r))
    (hΓ : ContinuousOn (fun r => chartGamma G (j (s₀,r)) (fderiv ℝ j (s₀,r) (0,1)))
      (Icc (0:ℝ) 1))
    (hKpar : ParallelAlong G (fun r => (j (s₀,r),fderiv ℝ j (s₀,r) (0,1)))
      (fun r => K (s₀,r)))
    (h0 : normCutPullNabla G j K (s₀,0) (1,0) = κ • K (s₀,0)) :
    ∀ r ∈ Icc (0:ℝ) 1, normCutPullNabla G j K (s₀,r) (1,0) = κ • K (s₀,r) := by
  let W := fun y => normCutPullNabla G j K y (1,0)
  have hLine (r : ℝ) : (s₀,0)+(r:ℝ) • ((0,1):ℝ×ℝ) = (s₀,r) := by
    apply Prod.ext <;> simp
  have hZ (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      normCutPullNabla G j W ((s₀,0)+r • (0,1)) (0,1) = 0 := by
    rw [hLine]
    exact horizon_generator_radial_parallel_cross_second_zero G j K (s₀,r) (0,1) (1,0)
      (hJet r hr) (hJ r hr) (hK r hr) (hPar r hr) (hCurv r hr)
  have h := horizon_actual_tube_radial_parallel_factor G j K W (s₀,0) (0,1) κ
    (fun r hr => by rw [hLine]; exact hW r hr) hZ
  simp_rw [hLine] at h
  exact h hΓ hKpar h0

end
end EMClassification
#print axioms EMClassification.horizon_original_screen_tube_longitudinal_parallel_fixed_ray