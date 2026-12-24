import TOD4_GRAPH_ACTUAL_JACOBI_HESSIAN_SPATIAL_R2
import TOD4_GRAPH_PHYSICAL_ANGLE_R2

/-! C30R Lemma angle, actual second covariant differentiation.
The same graph immersion, ambient g, its future unit normal n and
the normalized temporal observer V are preserved. Nothing has yet
been estimated or replaced by a scalar model. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def graphWrittenPair (G : Cov2) (j W V : E→SpaceTimeModel) (x : E) :=
  chartB G (j x) (W x) (V x)

theorem graphWrittenPair_actual_derivative
    (G : Cov2) (j W V : E→SpaceTimeModel) (x a : E)
    (M : MetricConnectionAt G (j x))
    (hj : DifferentiableAt ℝ j x) (hW : DifferentiableAt ℝ W x) (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ (graphWrittenPair G j W V) x a =
      chartB G (j x) (normCutPullNabla G j W x a) (V x) +
      chartB G (j x) (W x) (normCutPullNabla G j V x a) := by
  let r := normCutLine x a
  have h0 : r 0=x := by simp [r,normCutLine]
  have hG : DifferentiableAt ℝ (chartB G ∘ j) x := M.B.differentiableAt (by decide) |>.comp x hj
  have hv : DifferentiableAt ℝ (graphWrittenPair G j W V) x := (hG.clm_apply hW).clm_apply hV
  have h := M.pair_deriv (norm_cut_line_derivative j (A:=a) hj)
    (show (j ∘ r) 0=j x from congrArg j h0)
    (norm_cut_line_derivative W (A:=a) hW) (norm_cut_line_derivative V (A:=a) hV)
  have h' : HasDerivAt (graphWrittenPair G j W V ∘ r)
      (chartB G (j x) (normCutPullNabla G j W x a) (V x)+
        chartB G (j x) (W x) (normCutPullNabla G j V x a)) 0 := by
    simpa only [r,Function.comp_def,graphWrittenPair,normCutPullNabla,h0] using h
  exact (norm_cut_line_derivative (graphWrittenPair G j W V) (A:=a) hv).unique h'

theorem graphWrittenPair_actual_second
    (G : Cov2) (j W V : E→SpaceTimeModel) (x a b : E)
    (M : MetricConnectionAt G (j x))
    (hNear : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ W y ∧ DifferentiableAt ℝ V y)
    (hj : ContDiffAt ℝ (1+1) j x) (hW : ContDiffAt ℝ (1+1) W x)
    (hV : ContDiffAt ℝ (1+1) V x) :
    let g := chartB G (j x)
    let Wb := fun y=>normCutPullNabla G j W y b
    let Vb := fun y=>normCutPullNabla G j V y b
    fderiv ℝ (fun y=>fderiv ℝ (graphWrittenPair G j W V) y b) x a =
      g (normCutPullNabla G j Wb x a) (V x) +
      g (Wb x) (normCutPullNabla G j V x a) +
      g (normCutPullNabla G j W x a) (Vb x) +
      g (W x) (normCutPullNabla G j Vb x a) := by
  let Wb := fun y=>normCutPullNabla G j W y b
  let Vb := fun y=>normCutPullNabla G j V y b
  have hWb : DifferentiableAt ℝ Wb x := graphFamilyPullNabla_differentiable G j W x b M hj hW
  have hVb : DifferentiableAt ℝ Vb x := graphFamilyPullNabla_differentiable G j V x b M hj hV
  have hj' := hj.differentiableAt (by decide)
  have hW' := hW.differentiableAt (by decide)
  have hV' := hV.differentiableAt (by decide)
  have hEq : (fun y=>fderiv ℝ (graphWrittenPair G j W V) y b) =ᶠ[𝓝 x]
      fun y=>graphWrittenPair G j Wb V y+graphWrittenPair G j W Vb y :=
    hNear.mono (fun y hy=>graphWrittenPair_actual_derivative G j W V y b hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)
  have hG : DifferentiableAt ℝ (chartB G ∘ j) x := M.B.differentiableAt (by decide) |>.comp x hj'
  have h₁ : DifferentiableAt ℝ (graphWrittenPair G j Wb V) x := (hG.clm_apply hWb).clm_apply hV'
  have h₂ : DifferentiableAt ℝ (graphWrittenPair G j W Vb) x := (hG.clm_apply hW').clm_apply hVb
  dsimp only
  have hAdd := (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>graphWrittenPair G j Wb V y+graphWrittenPair G j W Vb y) x = _ at hAdd
  rw [hEq.fderiv_eq,hAdd]
  simp only [add_apply]
  rw [graphWrittenPair_actual_derivative G j Wb V x a M hj' hWb hV',
    graphWrittenPair_actual_derivative G j W Vb x a M hj' hW' hVb]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphWrittenPair_actual_derivative
#print axioms EMClassification.Tod4.graphWrittenPair_actual_second