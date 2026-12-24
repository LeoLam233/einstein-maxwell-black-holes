import TOD4_GRAPH_ACTUAL_JACOBI_VARIATION_R5

/-! A true normal stationary deformation differentiates its lapse
in space. Orthogonality is imposed only for the one spatial slot
under consideration, not for the vertical parameter direction. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graphNormal_spatialLapse_pair
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ) (x w u : E)
    (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : DifferentiableAt ℝ N x)
    (hL : DifferentiableAt ℝ L x)
    (hUnit : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (N y) = -1)
    (orth : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y u) = 0)
    (hNorm : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y) :
    chartB G (j x) (normCutPullNabla G j N x w) (fderiv ℝ j x u) = fderiv ℝ L x u := by
  rw [norm_cut_normal_pairing_transport G j N x w u M hj hN orth,
    graphFamily_normal_parameter_second G j N L x w u M hj hN hL hNorm]
  have hT := norm_cut_normal_derivative_tangent G j N x u M (hj.differentiableAt (by decide)) hN hUnit
  have hU := hUnit.self_of_nhds
  simp only [map_add,map_smul,smul_eq_mul,hT,hU,mul_zero,add_zero,mul_neg, mul_one,neg_neg]

theorem graphNormal_spatialLapse_germ
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ) (x w u : E)
    (M : ∀ᶠ y in 𝓝 x, MetricConnectionAt G (j y))
    (hj : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (1+1) j y)
    (hN : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ N y)
    (hL : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ L y)
    (hUnit : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (N y) = -1)
    (orth : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y u) = 0)
    (hNorm : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y) :
    ∀ᶠ y in 𝓝 x, chartB G (j y) (normCutPullNabla G j N y w) (fderiv ℝ j y u) = fderiv ℝ L y u := by
  rcases mem_nhds_iff.mp hUnit with ⟨A,hA,hOpenA,hxA⟩
  rcases mem_nhds_iff.mp orth with ⟨B,hB,hOpenB,hxB⟩
  rcases mem_nhds_iff.mp hNorm with ⟨C,hC,hOpenC,hxC⟩
  filter_upwards [M,hj,hN,hL,hOpenA.mem_nhds hxA,hOpenB.mem_nhds hxB,hOpenC.mem_nhds hxC]
    with y hy dJ dN dL yA yB yC
  have uN : ∀ᶠ z in 𝓝 y, chartB G (j z) (N z) (N z) = -1 := by
    filter_upwards [hOpenA.mem_nhds yA] with z hz
    exact hA hz
  have oN : ∀ᶠ z in 𝓝 y, chartB G (j z) (N z) (fderiv ℝ j z u) = 0 := by
    filter_upwards [hOpenB.mem_nhds yB] with z hz
    exact hB hz
  have nN : (fun z => fderiv ℝ j z w) =ᶠ[𝓝 y] fun z => L z • N z := by
    filter_upwards [hOpenC.mem_nhds yC] with z hz
    exact hC hz
  exact graphNormal_spatialLapse_pair G j N L y w u hy dJ dN dL uN oN nN

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphNormal_spatialLapse_pair
#print axioms EMClassification.Tod4.graphNormal_spatialLapse_germ