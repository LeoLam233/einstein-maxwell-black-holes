import TOD4_GRAPH_ACTUAL_METRIC_VARIATION_R2

/-! Pullback metric differentiation in an actual two-parameter graph
family. The normal deformation of the same graph induces the exact
2 L k; the meaning of k is not chosen from an independent coordinate
second-form array. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graphFamilySecondForm_symmetric_spatial_slots
    (G : Cov2) (j N : E → SpaceTimeModel) (x a b : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x)
    (orthA : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y a) = 0)
    (orthB : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y b) = 0) :
    graphFamilySecondForm G j N a b x = graphFamilySecondForm G j N b a x := by
  unfold graphFamilySecondForm
  rw [norm_cut_normal_pairing_transport G j N x a b M hj hN orthB,
    norm_cut_normal_pairing_transport G j N x b a M hj hN orthA,
    immersionSecond_apply,immersionSecond_apply,
    hj.isSymmSndFDerivAt (by simp; decide) a b,M.torsion]

theorem graphFamilyInduced_normal_spatial_variation
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ) (x w a b : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x) (hL : DifferentiableAt ℝ L x)
    (hNormFlow : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y)
    (orthA : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y a) = 0)
    (orthB : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y b) = 0) :
    fderiv ℝ (graphFamilyInduced G j a b) x w = 2*L x*graphFamilySecondForm G j N a b x := by
  let J := fderiv ℝ j x
  let g := chartB G (j x)
  have ho : g (N x) (J b) = 0 := orthB.self_of_nhds
  have ho' : g (J a) (N x) = 0 := (M.symm (J a) (N x)).trans orthA.self_of_nhds
  have hK (u v : E) : g (normCutPullNabla G j N x u) (J v) =
      graphFamilySecondForm G j N u v x := rfl
  have hK' : g (J a) (normCutPullNabla G j N x b) =
      graphFamilySecondForm G j N a b x := by
    rw [M.symm,hK,graphFamilySecondForm_symmetric_spatial_slots G j N x b a M hj hN orthB orthA]
  rw [graphFamilyInduced_actual_variation G j x w a b M hj,
    graphFamily_normal_parameter_second G j N L x w a M hj hN hL hNormFlow,
    graphFamily_normal_parameter_second G j N L x w b M hj hN hL hNormFlow]
  change (g (fderiv ℝ L x a • N x + L x • normCutPullNabla G j N x a) (J b) +
      g (J a) (fderiv ℝ L x b • N x + L x • normCutPullNabla G j N x b)) = _
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ho,ho',hK,hK',mul_zero,zero_add]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphFamilySecondForm_symmetric_spatial_slots
#print axioms EMClassification.Tod4.graphFamilyInduced_normal_spatial_variation
