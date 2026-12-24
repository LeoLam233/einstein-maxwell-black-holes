import TOD6_HORIZON_BOOST_SCREEN_LIMIT_R3
import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The actual common-chart geodesic state limits used in the
boost construction. The inverse has lost only its longitudinal
component, not the screen displacement. -/
theorem horizon_boost_actual_state_limits
    {z zn₀ : SpaceTimeModel} {zn : ℕ → SpaceTimeModel}
    (hz : Tendsto zn atTop (𝓝 zn₀))
    (lam : ℕ → ℝ) (hLam : Tendsto lam atTop atTop)
    {K K' E₁ E₂ E₁' E₂' : ℕ → SpaceTimeModel}
    (K₀ K'₀ E₁₀ E₂₀ E₁'₀ E₂'₀ : SpaceTimeModel)
    (hK : Tendsto K atTop (𝓝 K₀)) (hK' : Tendsto K' atTop (𝓝 K'₀))
    (hE₁ : Tendsto E₁ atTop (𝓝 E₁₀)) (hE₂ : Tendsto E₂ atTop (𝓝 E₂₀))
    (hE₁' : Tendsto E₁' atTop (𝓝 E₁'₀)) (hE₂' : Tendsto E₂' atTop (𝓝 E₂'₀))
    (k a b : ℝ) :
    Tendsto (fun n => ((z,((lam n)⁻¹*k) • K n+a • E₁ n+b • E₂ n) : GeodesicState))
      atTop (𝓝 ((z,a • E₁₀+b • E₂₀) : GeodesicState)) ∧
    Tendsto (fun n => ((zn n,k • K' n+a • E₁' n+b • E₂' n) : GeodesicState))
      atTop (𝓝 ((zn₀,k • K'₀+a • E₁'₀+b • E₂'₀) : GeodesicState)) := by
  have hInv := horizon_reciprocal_boost_tendsto_zero lam hLam
  have hC : Tendsto (fun n => (lam n)⁻¹*k) atTop (𝓝 0) := by
    simpa only [zero_mul] using hInv.mul
      (show Tendsto (fun _ : ℕ => k) atTop (𝓝 k) from tendsto_const_nhds)
  have hSc (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have h0 := ((hC.smul hK).add ((hSc a).smul hE₁)).add ((hSc b).smul hE₂)
  constructor
  · exact tendsto_const_nhds.prodMk_nhds (by simpa only [zero_smul,zero_add] using h0)
  · exact hz.prodMk_nhds
      (((tendsto_const_nhds.smul hK').add (tendsto_const_nhds.smul hE₁')).add
        (tendsto_const_nhds.smul hE₂'))

end
end EMClassification
#print axioms EMClassification.horizon_boost_actual_state_limits

