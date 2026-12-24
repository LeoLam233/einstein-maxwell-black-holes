import TOD6_HORIZON_SCALED_MOLLIFICATION_UNIFORM_VALUE_R4

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizonScaledMollification_tendsto_value
    (f K : SpaceModel → ℝ) {C : NNReal} (hf : LipschitzWith C f)
    (hK : HasCompactSupport K) (hKc : Continuous K)
    (hKPos : ∀ z, 0 ≤ K z) (hMass : (∫ z : SpaceModel, K z) = 1)
    {M : ℝ} (hK₀ : ∀ z, M < ‖z‖ → K z = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (x : SpaceModel) :
    Tendsto (fun n => horizonScaledMollification f K (r n) x) atTop (𝓝 (f x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hR : Tendsto (fun n => (C:ℝ)*r n*M) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,zero_mul] using (tendsto_const_nhds.mul hr₀).mul_const M
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hR
  exact Eventually.of_forall (fun n => by
    rw [Real.dist_eq]
    exact horizonScaledMollification_uniform_approximation f K hf hK hKc hKPos hMass (hr n) hK₀ x)

end
end EMClassification
#print axioms EMClassification.horizonScaledMollification_tendsto_value