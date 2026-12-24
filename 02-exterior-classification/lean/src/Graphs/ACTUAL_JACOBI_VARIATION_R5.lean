import TOD2_NORM_GAUSS_CHAIN_R2
import TOD4_GRAPH_PHYSICAL_ANGLE_R2

/-! First variation of the original second fundamental form for a
genuine two-parameter immersion, with its ambient curvature, mixed
parameter derivatives, and normal terms all in the same actual metric. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped ContDiff Topology Manifold BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def graphFamilySecondForm (G : Cov2) (j N : E → SpaceTimeModel) (a b : E) (x : E) : ℝ :=
  chartB G (j x) (normCutPullNabla G j N x a) (fderiv ℝ j x b)

theorem graphFamilyPullNabla_differentiable
    (G : Cov2) (j W : E → SpaceTimeModel) (x u : E)
    (M : MetricConnectionAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) (hW : ContDiffAt ℝ (1+1) W x) :
    DifferentiableAt ℝ (fun y => normCutPullNabla G j W y u) x := by
  have hj' := hj.differentiableAt (by decide)
  have hW' := hW.differentiableAt (by decide)
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
    (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have dW : DifferentiableAt ℝ (fderiv ℝ W) x :=
    (hW.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have dg : DifferentiableAt ℝ (fun y:E => chartGamma G (j y)) x :=
    DifferentiableAt.comp (g:=chartGamma G) (f:=j) x M.Γ hj'
  exact (dW.clm_apply (differentiableAt_const u)).add
    ((dg.clm_apply (dJ.clm_apply (differentiableAt_const u))).clm_apply hW')

theorem graphFamilySecondForm_variation
    (G : Cov2) (j N : E → SpaceTimeModel) (x w a b : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : ContDiffAt ℝ (1+1) N x) :
    let J := fderiv ℝ j x
    let g := chartB G (j x)
    let nablaN := fun u => normCutPullNabla G j N x u
    fderiv ℝ (graphFamilySecondForm G j N a b) x w =
      g (normCutPullNabla G j (fun y => normCutPullNabla G j N y w) x a) (J b) +
      g (normChartCurvature G (j x) (J w) (J a) (N x)) (J b) +
      g (nablaN a) (immersionSecond G j x w b) := by
  let J := fderiv ℝ j x
  let g := chartB G (j x)
  let Na := fun y => normCutPullNabla G j N y a
  let Jb := fun y => fderiv ℝ j y b
  let r := normCutLine x w
  have hr0 : r 0 = x := by simp [r,normCutLine]
  have hj' := hj.differentiableAt (by decide)
  have hNa : DifferentiableAt ℝ Na x := graphFamilyPullNabla_differentiable G j N x a M hj hN
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
    (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hJb : DifferentiableAt ℝ Jb x := dJ.clm_apply (differentiableAt_const b)
  have hBd : DifferentiableAt ℝ (chartB G ∘ j) x := M.B.differentiableAt (by decide) |>.comp x hj'
  have hF : DifferentiableAt ℝ (graphFamilySecondForm G j N a b) x :=
    (hBd.clm_apply hNa).clm_apply hJb
  have dB := (norm_cut_line_derivative (fderiv ℝ j) (A:=w) dJ).clm_apply
    (hasDerivAt_const (0:ℝ) b)
  simp only [map_zero,add_zero] at dB
  have D := M.pair_deriv (norm_cut_line_derivative j (A:=w) hj')
    (show (j ∘ r) 0 = j x from congrArg j hr0)
    (norm_cut_line_derivative Na (A:=w) hNa) dB
  have Deriv : HasDerivAt (graphFamilySecondForm G j N a b ∘ r)
      (g (normCutPullNabla G j Na x w) (J b) + g (Na x) (immersionSecond G j x w b)) 0 := by
    have h0 : normCutLine x w 0 = x := hr0
    simpa only [r,graphFamilySecondForm,Function.comp_def,h0,normCutPullNabla,Na,Jb,
      J,g,immersionSecond_apply] using D
  have hD := (norm_cut_line_derivative _ (A:=w) hF).unique Deriv
  have hR := norm_cut_actual_ambient_curvature_pullback G j N x w a M hj hN
  have hC : normCutPullNabla G j Na x w =
      normCutPullNabla G j (fun y => normCutPullNabla G j N y w) x a +
      normChartCurvature G (j x) (J w) (J a) (N x) := by
    change normCutPullNabla G j Na x w -
      normCutPullNabla G j (fun y => normCutPullNabla G j N y w) x a =
        normChartCurvature G (j x) (J w) (J a) (N x) at hR
    rw [← hR]
    abel
  rw [hD,hC,map_add,add_apply]

theorem graphFamily_normal_parameter_second
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ) (x w a : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x) (hL : DifferentiableAt ℝ L x)
    (hNormFlow : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y) :
    immersionSecond G j x w a =
      fderiv ℝ L x a • N x + L x • normCutPullNabla G j N x a := by
  have hSym : immersionSecond G j x w a = immersionSecond G j x a w := by
    rw [immersionSecond_apply,immersionSecond_apply,
      hj.isSymmSndFDerivAt (by simp; decide) w a,M.torsion]
  have hRead : normCutPullNabla G j (fun y => fderiv ℝ j y w) x a = immersionSecond G j x a w := by
    simpa using norm_cut_pull_moving_tangents G j (fun _ : E => w) x a hj (differentiableAt_const w)
  rw [hSym,← hRead, norm_cut_pull_nabla_congr G j _ _ x a hNormFlow]
  exact norm_cut_pull_nabla_smul G j N L x a hN hL

theorem graphFamily_normal_variation_gradient_pair
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ) (x w a : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x) (hL : DifferentiableAt ℝ L x)
    (hNormFlow : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y)
    (unit : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (N y) = -1)
    (orth : ∀ᶠ y in 𝓝 x, chartB G (j y) (N y) (fderiv ℝ j y a) = 0) :
    chartB G (j x) (normCutPullNabla G j N x w) (fderiv ℝ j x a) = fderiv ℝ L x a := by
  rw [norm_cut_normal_pairing_transport G j N x w a M hj hN orth,
    graphFamily_normal_parameter_second G j N L x w a M hj hN hL hNormFlow]
  have h0 := norm_cut_normal_derivative_tangent G j N x a M (hj.differentiableAt (by decide)) hN unit
  simp only [map_add,map_smul,smul_eq_mul,unit.self_of_nhds,h0,mul_zero,add_zero,mul_neg, mul_one,neg_neg]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphFamilySecondForm_variation
#print axioms EMClassification.Tod4.graphFamily_normal_parameter_second
#print axioms EMClassification.Tod4.graphFamily_normal_variation_gradient_pair