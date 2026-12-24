import C30RTod5TheActualRatioCutCarriesTheSameOriginalMetricErrorToTheWholePhysicalBarrierFirstJetR2
import C30RSeatEndsTheInstalledPhysicalADMLapseGramAndShiftSwitchKeepsTheWholeUniformLinearFirstJetErrorOfTheSameMetricOnItsActualRatioAnnulusR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
/-- For the *same* genuine comparison graph the slope and its full
derivative cancel, so the already paid metric-jet price transfers with
constant one. No extra factor from a fictitious linear matrix cutoff. -/
theorem the_same_real_comparison_graph_retains_the_entire_first_jet_price_of_its_actual_nonlinear_end_switch_with_constant_one
    (G M:Cov2)(q:GraphSlopeField)(z:E)(B:ℝ)
    (gd:DifferentiableAt ℝ G z)(md:DifferentiableAt ℝ M z)(qd:DifferentiableAt ℝ q z)
    (price:‖actualPhysicalFullMetricJet G z-actualPhysicalFullMetricJet M z‖≤B):
    ‖c30rTod5NativeBarrierFirstJetOf G q z-c30rTod5NativeBarrierFirstJetOf M q z‖≤B:=by
  let J:=fderiv ℝ G z
  let L:=fderiv ℝ M z
  let S:=fderiv ℝ q z
  have bp:0≤B:=(norm_nonneg _).trans price
  let dG:E→C30RTod5BarrierSlot:=fun w=>(G w,q w)
  let dM:E→C30RTod5BarrierSlot:=fun w=>(M w,q w)
  have g':HasFDerivAt dG (J.prod S) z:=gd.hasFDerivAt.prodMk qd.hasFDerivAt
  have m':HasFDerivAt dM (L.prod S) z:=md.hasFDerivAt.prodMk qd.hasFDerivAt
  change ‖(G z,(fun i:Ix4=>J (eAxis i)))-(M z,(fun i:Ix4=>L (eAxis i)))‖≤B at price
  rw [Prod.norm_def,max_le_iff] at price
  have val:‖G z-M z‖≤B:=price.1
  have derivs:∀i:Ix4,‖J (eAxis i)-L (eAxis i)‖≤B:=(pi_norm_le_iff_of_nonneg bp).1 price.2
  have cancel(X Y:Mat)(w:Ix3→ℝ)(h:‖X-Y‖≤B):‖(X,w)-(Y,w)‖≤B:=by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨h,by change ‖w-w‖≤B;simpa only [sub_self,norm_zero] using bp⟩
  change ‖(dG z,(fun i=>fderiv ℝ dG z (eAxis i)))-(dM z,(fun i=>fderiv ℝ dM z (eAxis i)))‖≤B
  rw [g'.fderiv,m'.fderiv,Prod.norm_def,max_le_iff]
  refine ⟨cancel (G z) (M z) (q z) val,(pi_norm_le_iff_of_nonneg bp).2 (fun i=>?_)⟩
  exact cancel (J (eAxis i)) (L (eAxis i)) (S (eAxis i)) (derivs i)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_real_comparison_graph_retains_the_entire_first_jet_price_of_its_actual_nonlinear_end_switch_with_constant_one
