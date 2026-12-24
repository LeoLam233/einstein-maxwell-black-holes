import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_SMOOTH_RECOMPOSE_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPLETE_H1_CHAIN_R6
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! If the same C² graph is totally geodesic, its full Hessian
is a smooth function of its own first jet. This purely local
step bootstraps that original graph to every finite order on
one fixed domain, useful on the real horizon geometry. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_full_written_jet_local_regular
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (n : ℕ)
    (U : ContDiffOn ℝ ((n:WithTop ENat)+1) u Ω) :
    ContDiffOn ℝ (n:WithTop ENat) (actualGraphFullJetDisplay u) Ω := by
  have D : ContDiffOn ℝ (n:WithTop ENat) (fderiv ℝ u) Ω :=
    U.fderiv_of_isOpen Ω.isOpen (by rfl)
  have s : (n:WithTop ENat)≤(n:WithTop ENat)+1 := le_add_of_nonneg_right bot_le
  exact contDiffOn_id.prodMk ((U.of_le s).prodMk (actualGraphWrittenDualCLM.contDiff.comp_contDiffOn D))

set_option maxHeartbeats 1000000 in
theorem actualGraph_hessian_is_same_smooth_first_jet_implies_smooth
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (u₂ : ContDiffOn ℝ 2 u Ω)
    (O : Set ActualGraphFullJet) (R : Ix3→Ix3→ActualGraphFullJet→ℝ)
    (r : ∀ i j,ContDiffOn ℝ ∞ (R i j) O)
    (jet : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (h : ∀ x∈Ω,∀ i j,graphCoreHessian u x i j=R i j (actualGraphFullJetDisplay u x)) :
    ContDiffOn ℝ ∞ u Ω := by
  have dU : DifferentiableOn ℝ u Ω := u₂.differentiableOn (by norm_num)
  have dV (j : Ix3) : DifferentiableOn ℝ (actualGraphAxisDerivative j u) Ω :=
    (actualGraph_axis_derivative_local_regular Ω Ω.isOpen j u 1 u₂).differentiableOn one_ne_zero
  have T (n : ℕ) : ContDiffOn ℝ ((n:WithTop ENat)+1) u Ω := by
    induction n with
    | zero =>
      exact u₂.of_le (by norm_num)
    | succ n ih =>
      have J := actualGraph_full_written_jet_local_regular Ω u n ih
      have w (j : Ix3) : ContDiffOn ℝ ((n:WithTop ENat)+1) (actualGraphAxisDerivative j u) Ω := by
        apply actualGraph_recompose_all_axes_local_regular Ω _ _ (by simp) (dV j)
        intro i
        have A : ContDiffOn ℝ (n:WithTop ENat) (R i j∘actualGraphFullJetDisplay u) Ω :=
          ((r i j).of_le (by simp)).comp J jet
        apply A.congr
        intro x hx
        change graphCoreHessian u x i j=R i j (actualGraphFullJetDisplay u x)
        exact h x hx i j
      have U := actualGraph_recompose_all_axes_local_regular Ω u ((n:WithTop ENat)+1) (by simp) dU w
      simpa only [Nat.cast_succ] using U
  rw [contDiffOn_infty]
  intro n
  exact (T n).of_le (le_add_of_nonneg_right bot_le)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_full_written_jet_local_regular
#print axioms EMClassification.Tod4.actualGraph_hessian_is_same_smooth_first_jet_implies_smooth
