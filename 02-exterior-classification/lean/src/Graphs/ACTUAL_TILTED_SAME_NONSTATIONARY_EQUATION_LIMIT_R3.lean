import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3
import TOD4_GRAPH_ACTUAL_VERTICAL_CLASSICAL_DIV_TO_APPENDIX_TEST_R2
import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_SMOOTH_JETS_ENTER_EXACT_CORE_R4

/-! The true tilted-chart equation keeps its frozen physical
time source. Passing the same graph's C² jets to a limit
preserves the nonstationary equation, including that source. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphTiltedWrittenJetResidual
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (J : ActualGraphFullJet) (H : Ix3→Ix3→ℝ) : ℝ :=
    (∑ i : Ix3,((fderiv ℝ (F i) J) (endUnitAxis i,0,0)+
      J.2.2 i*(fderiv ℝ (F i) J) (0,1,0)+
      ∑ k : Ix3,(fderiv ℝ (F i) J) (0,0,endUnitAxis k)*H i k))-G J

theorem actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ)
    (x : SpaceModel) (d : DifferentiableAt ℝ u x) (D : DifferentiableAt ℝ (fderiv ℝ u) x)
    (f : ∀ i,DifferentiableAt ℝ (F i) (actualGraphFullJetDisplay u x)) :
    actualGraphTiltedWrittenJetResidual F G (actualGraphFullJetDisplay u x)
        (graphCoreHessian u x)=
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (F i∘actualGraphFullJetDisplay u) x)-
        G (actualGraphFullJetDisplay u x) := by
  unfold actualGraphTiltedWrittenJetResidual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have E := actualGraph_same_smooth_jet_chain (F i) u x i (f i) d D
  dsimp only at E
  rw [←actualGraph_same_regraph_actual_slope_in_Appendix_axis u x i] at E
  exact E.symm

theorem actualGraph_true_tilted_nonstationary_jet_equation_survives_same_limit
    (F : ℕ→Ix3→ActualGraphFullJet→ℝ) (G : ℕ→ActualGraphFullJet→ℝ)
    (F₀ : Ix3→ActualGraphFullJet→ℝ) (G₀ : ActualGraphFullJet→ℝ)
    (J : ℕ→ActualGraphFullJet) (J₀ : ActualGraphFullJet)
    (H : ℕ→Ix3→Ix3→ℝ) (H₀ : Ix3→Ix3→ℝ)
    (p : ∀ i,Tendsto (fun n=>(J n).2.2 i) atTop (𝓝 (J₀.2.2 i)))
    (h : ∀ i k,Tendsto (fun n=>H n i k) atTop (𝓝 (H₀ i k)))
    (q : ∀ i d,Tendsto (fun n=>fderiv ℝ (F n i) (J n) d) atTop
      (𝓝 (fderiv ℝ (F₀ i) J₀ d)))
    (s : Tendsto (fun n=>G n (J n)) atTop (𝓝 (G₀ J₀)))
    (law : ∀ᶠ n in atTop,actualGraphTiltedWrittenJetResidual (F n) (G n) (J n) (H n)=0) :
    actualGraphTiltedWrittenJetResidual F₀ G₀ J₀ H₀=0 := by
  have C : Tendsto (fun n=>actualGraphTiltedWrittenJetResidual (F n) (G n) (J n) (H n))
      atTop (𝓝 (actualGraphTiltedWrittenJetResidual F₀ G₀ J₀ H₀)) := by
    unfold actualGraphTiltedWrittenJetResidual
    refine (tendsto_finsetSum _ (fun i _=>?_)).sub s
    exact ((q i (endUnitAxis i,0,0)).add ((p i).mul (q i (0,1,0)))).add
      (tendsto_finsetSum _ (fun k _=>(q i (0,0,endUnitAxis k)).mul (h i k)))
  exact tendsto_nhds_unique C (tendsto_const_nhds.congr' (law.mono (fun _ W=>W.symm)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation
#print axioms EMClassification.Tod4.actualGraph_true_tilted_nonstationary_jet_equation_survives_same_limit
