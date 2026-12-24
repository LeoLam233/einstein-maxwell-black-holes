import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_FIRST_WORD_LAW
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_SMOOTH_RECOMPOSE_R2

/-! Higher written jet regularity uses the original bundled
Fréchet derivative; it does not introduce an auxiliary vector
field in a different representative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_true_jet_local_regular
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (n : WithTop ENat)
    (uc : ContDiffOn ℝ (n+1) u Ω) :
    ContDiffOn ℝ n (actualGraphFullJetDisplay u) Ω := by
  unfold actualGraphFullJetDisplay
  have U := uc.of_le (le_add_of_nonneg_right (by simp) : n≤n+1)
  have V := uc.fderiv_of_isOpen Ω.isOpen (m:=n) le_rfl
  exact contDiffOn_id.prodMk (U.prodMk (actualGraphWrittenDualCLM.contDiff.comp_contDiffOn V))

theorem actualGraph_axis_words_exact_order_Hessian
    (I : List Ix3) (u : SpaceModel→ℝ) (x : SpaceModel) (i j : Ix3) :
    graphCoreHessian (actualGraphIteratedAxisDerivative I u) x i j=
      actualGraphIteratedAxisDerivative (i::j::I) u x := rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_jet_local_regular
#print axioms EMClassification.Tod4.actualGraph_axis_words_exact_order_Hessian
