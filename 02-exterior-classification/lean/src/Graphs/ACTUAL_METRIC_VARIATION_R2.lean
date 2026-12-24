import TOD4_GRAPH_ACTUAL_JACOBI_VARIATION_R5

/-! Pullback metric differentiation in an actual two-parameter graph
family. The normal deformation of the same graph induces the exact
2 L k; the meaning of k is not chosen from an independent coordinate
second-form array. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def graphFamilyInduced (G : Cov2) (j : E → SpaceTimeModel) (a b : E) (x : E) : ℝ :=
  chartB G (j x) (fderiv ℝ j x a) (fderiv ℝ j x b)

theorem graphFamilyInduced_actual_variation
    (G : Cov2) (j : E → SpaceTimeModel) (x w a b : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x) :
    let J := fderiv ℝ j x
    let g := chartB G (j x)
    fderiv ℝ (graphFamilyInduced G j a b) x w =
      g (immersionSecond G j x w a) (J b) + g (J a) (immersionSecond G j x w b) := by
  let J := fderiv ℝ j x
  let g := chartB G (j x)
  let r := normCutLine x w
  have hr0 : r 0 = x := by simp [r,normCutLine]
  have hj' := hj.differentiableAt (by decide)
  have dJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
    (hj.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have hBd : DifferentiableAt ℝ (chartB G ∘ j) x :=
    M.B.differentiableAt (by decide) |>.comp x hj'
  have hTang (u : E) : DifferentiableAt ℝ (fun y => fderiv ℝ j y u) x :=
    dJ.clm_apply (differentiableAt_const u)
  have hF : DifferentiableAt ℝ (graphFamilyInduced G j a b) x :=
    (hBd.clm_apply (hTang a)).clm_apply (hTang b)
  have d (u : E) : HasDerivAt (fun s : ℝ => fderiv ℝ j (r s) u)
      ((fderiv ℝ (fderiv ℝ j) x) w u) 0 := by
    have h := (norm_cut_line_derivative (fderiv ℝ j) (A:=w) dJ).clm_apply
      (hasDerivAt_const (0:ℝ) u)
    simpa only [Function.comp_def, map_zero, add_zero] using h
  have dPair := M.pair_deriv (norm_cut_line_derivative j (A:=w) hj')
    (show (j ∘ r) 0=j x from congrArg j hr0) (d a) (d b)
  let dH := g (immersionSecond G j x w a) (J b) + g (J a) (immersionSecond G j x w b)
  have dRead : HasDerivAt (graphFamilyInduced G j a b ∘ r) dH 0 := by
    simpa only [Function.comp_def,graphFamilyInduced,immersionSecond_apply,hr0,dH,J,g] using dPair
  exact (norm_cut_line_derivative _ (A:=w) hF).unique dRead

theorem graphFamilySecondForm_symmetric_same_normal
    (G : Cov2) (j N : E → SpaceTimeModel) (x a b : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x)
    (orth : ∀ᶠ y in 𝓝 x, ∀ u, chartB G (j y) (N y) (fderiv ℝ j y u) = 0) :
    graphFamilySecondForm G j N a b x = graphFamilySecondForm G j N b a x := by
  unfold graphFamilySecondForm
  rw [norm_cut_normal_pairing_transport G j N x a b M hj hN (orth.mono (fun _ h => h b)),
    norm_cut_normal_pairing_transport G j N x b a M hj hN (orth.mono (fun _ h => h a)),
    immersionSecond_apply,immersionSecond_apply,
    hj.isSymmSndFDerivAt (by simp; decide) a b,M.torsion]

theorem graphFamilyInduced_normal_variation
    (G : Cov2) (j N : E → SpaceTimeModel) (L : E → ℝ) (x w a b : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x) (hL : DifferentiableAt ℝ L x)
    (hNormFlow : (fun y => fderiv ℝ j y w) =ᶠ[𝓝 x] fun y => L y • N y)
    (orth : ∀ᶠ y in 𝓝 x, ∀ u, chartB G (j y) (N y) (fderiv ℝ j y u) = 0) :
    fderiv ℝ (graphFamilyInduced G j a b) x w = 2*L x*graphFamilySecondForm G j N a b x := by
  let J := fderiv ℝ j x
  let g := chartB G (j x)
  have ho (u : E) : g (N x) (J u) = 0 := orth.self_of_nhds u
  have ho' : g (J a) (N x) = 0 := (M.symm (J a) (N x)).trans (ho a)
  have hK (u v : E) : g (normCutPullNabla G j N x u) (J v) =
      graphFamilySecondForm G j N u v x := rfl
  have hK' : g (J a) (normCutPullNabla G j N x b) =
      graphFamilySecondForm G j N a b x := by
    rw [M.symm,hK,graphFamilySecondForm_symmetric_same_normal G j N x b a M hj hN orth]
  rw [graphFamilyInduced_actual_variation G j x w a b M hj,
    graphFamily_normal_parameter_second G j N L x w a M hj hN hL hNormFlow,
    graphFamily_normal_parameter_second G j N L x w b M hj hN hL hNormFlow]
  change (g (fderiv ℝ L x a • N x + L x • normCutPullNabla G j N x a) (J b) +
      g (J a) (fderiv ℝ L x b • N x + L x • normCutPullNabla G j N x b)) = _
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ho,ho',hK,hK',mul_zero,zero_add]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphFamilyInduced_actual_variation
#print axioms EMClassification.Tod4.graphFamilySecondForm_symmetric_same_normal
#print axioms EMClassification.Tod4.graphFamilyInduced_normal_variation
