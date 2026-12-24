import TOD4_GRAPH_ACTUAL_JACOBI_HESSIAN_R2

/-! Regular local normal deformation of the same immersion: identify
the induced Hessian inside the ambient first variation of k. Both
normal and covector derivative are computed along the original graph. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 950000 in
theorem graphFamilyNormalHessian_from_spatial_pairing
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ)
    (x w a b C : E) (k : ℝ) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : ContDiffAt ℝ (1+1) N x)
    (hUnit : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (N y) = -1)
    (pairB : ∀ᶠ y in 𝓝 x,
      chartB G (j y) (normCutPullNabla G j N y w) (fderiv ℝ j y b) = fderiv ℝ L y b)
    (pairC : chartB G (j x) (normCutPullNabla G j N x w) (fderiv ℝ j x C) = fderiv ℝ L x C)
    (hSplit : immersionSecond G j x a b = (fderiv ℝ j x) C + k • N x) :
    chartB G (j x) (normCutPullNabla G j (fun y => normCutPullNabla G j N y w) x a)
        (fderiv ℝ j x b) =
      graphFamilyNormalHessian L x a b C := by
  let J := fderiv ℝ j x
  let g := chartB G (j x)
  let r := normCutLine x a
  let W := fun y => normCutPullNabla G j N y w
  let B := fun y : E => fderiv ℝ j y b
  let Q := fun y => chartB G (j y) (W y) (B y)
  have hr0 : r 0 = x := by simp [r,normCutLine]
  have hj' := hj.differentiableAt (by decide)
  have hN' := hN.differentiableAt (by decide)
  have hW : DifferentiableAt ℝ W x := graphFamilyPullNabla_differentiable G j N x w M hj hN
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
    (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hB : DifferentiableAt ℝ B x := dJ.clm_apply (differentiableAt_const b)
  have hG : DifferentiableAt ℝ (chartB G ∘ j) x :=
    (M.B.differentiableAt (by decide)).comp x hj'
  have hQ : DifferentiableAt ℝ Q x := (hG.clm_apply hW).clm_apply hB
  have dB := (norm_cut_line_derivative (fderiv ℝ j) (A:=a) dJ).clm_apply
    (hasDerivAt_const (0:ℝ) b)
  simp only [map_zero,add_zero] at dB
  have dQ := M.pair_deriv (norm_cut_line_derivative j (A:=a) hj')
    (show (j ∘ r) 0 = j x from congrArg j hr0)
    (norm_cut_line_derivative W (A:=a) hW) dB
  have hDer : HasDerivAt (Q ∘ r)
      (g (normCutPullNabla G j W x a) (J b) +
        g (W x) (immersionSecond G j x a b)) 0 := by
    have h0 : normCutLine x a 0 = x := hr0
    simpa only [r,Q,B,Function.comp_def,h0,normCutPullNabla,J,g,immersionSecond_apply] using dQ
  have hExact := (norm_cut_line_derivative Q (A:=a) hQ).unique hDer
  have hEquality : Q =ᶠ[𝓝 x] fun y => fderiv ℝ L y b :=
    pairB
  have hT : g (W x) (N x) = 0 :=
    (M.symm (W x) (N x)).trans
      (norm_cut_normal_derivative_tangent G j N x w M hj' hN' hUnit)
  have hh : g (W x) (J C) = fderiv ℝ L x C := pairC
  rw [hEquality.fderiv_eq,hSplit,map_add,map_smul,smul_eq_mul,hh,hT,mul_zero,add_zero] at hExact
  change g (normCutPullNabla G j W x a) (J b) =
    fderiv ℝ (fun y => fderiv ℝ L y b) x a - fderiv ℝ L x C
  exact eq_sub_of_add_eq hExact.symm
  
theorem graphFamilyNormalHessian_actual_spatial_second
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ)
    (x w a b C : E) (k : ℝ) (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hN : ContDiffAt ℝ (1+1) N x)
    (hL : ContDiffAt ℝ (1+1) L x)
    (hUnit : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (N y) = -1)
    (pairB : ∀ᶠ y in 𝓝 x,
      chartB G (j y) (normCutPullNabla G j N y w) (fderiv ℝ j y b) = fderiv ℝ L y b)
    (pairC : chartB G (j x) (normCutPullNabla G j N x w) (fderiv ℝ j x C) = fderiv ℝ L x C)
    (hNormFlow : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y)
    (hSplit : immersionSecond G j x a b = (fderiv ℝ j x) C + k • N x) :
    let J := fderiv ℝ j x
    let g := chartB G (j x)
    fderiv ℝ (graphFamilySecondForm G j N a b) x w =
      graphFamilyNormalHessian L x a b C +
      g (normChartCurvature G (j x) (J w) (J a) (N x)) (J b) +
      L x*g (normCutPullNabla G j N x a) (normCutPullNabla G j N x b) := by
  rw [graphFamilySecondForm_variation G j N x w a b M hj hN,
    graphFamilyNormalHessian_from_spatial_pairing G j N L x w a b C k M hj hN hUnit pairB pairC hSplit,
    graphFamily_normal_parameter_second G j N L x w b M hj (hN.differentiableAt (by decide))
      (hL.differentiableAt (by decide)) hNormFlow]
  have ht :
      chartB G (j x) (normCutPullNabla G j N x a) (N x) = 0 :=
    (M.symm _ _).trans (norm_cut_normal_derivative_tangent G j N x a M
      (hj.differentiableAt (by decide)) (hN.differentiableAt (by decide)) hUnit)
  simp only [map_add,map_smul,smul_eq_mul,ht,mul_zero,zero_add]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphFamilyNormalHessian_from_spatial_pairing
#print axioms EMClassification.Tod4.graphFamilyNormalHessian_actual_spatial_second
