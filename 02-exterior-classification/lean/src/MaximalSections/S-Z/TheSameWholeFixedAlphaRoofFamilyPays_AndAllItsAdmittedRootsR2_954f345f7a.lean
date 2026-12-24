import C30RTod5TheSameFixedAlphaSmallSlopeBookPaysItsUniformActualTimeObserverAngleAndSmallNativeBaseLapse

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

set_option maxHeartbeats 0 in
/-- A single genuine fixed-alpha room gives its actual comparison circle
price at every ultimately small scale. The radius of the angular receiving
window, the pressure floor and the native temporal angle price are chosen
before requesting any accuracy for the physical base lapse. Only roots
that actually exist enter the estimates, and only the given local graph
germ is used at its own event. -/
theorem c30rTod5_one_true_fixed_alpha_comparison_window_pays_all_native_base_lapse_tolerances_and_its_original_time_angle_before_any_late_root
    {I:Type*}(ε:I→ℝ)(G:I→Cov2)(h:I→V→ℝ)(T:I→E→E)
    (nativeLapse:I→V→ℝ)(scale:I→E→ℝ)
    (U:Set V)(Uo:IsOpen U)(p:V)(hp:p∈U)(W:Set E)(Wo:IsOpen W)
    (pW:actualAxisRepack.symm (0,p)∈W)(B A b l D C ν:ℝ)
    (B0:0≤B)(A0:0≤A)(bp:0<b)(lp:0<l)(D0:0≤D)(C1:1≤C)(νp:0<ν):
    let j:=fun e=>actualGraphTiltedRepackImmersion (h e)
    let P:=fun e=>actualGraphVerticalPhysicalSlope (h e)
    let n:=fun e x=>stationaryGraphNormalCoord (G e) (P e) (j e x)
    (∀e:I,0<ε e)→
    (∀e:I,ContDiffOn ℝ ∞ (h e) U)→
    (∀e:I,∀i j,ContDiffOn ℝ ∞ (fun z=>G e z i j) W)→
    (∀e:I,∀z∈W,(G e z).det≤ -ν ∧ (G e z).transpose=G e z ∧
      (∃L:E≃L[ℝ]E,∀v w,chartB (G e) z v w=graphMinkowskiPair (L v) (L w)) ∧
      b^2≤ -G e z 0 0 ∧ l≤graphActualClockSquare (G e) (axisRead 0) z ∧
      graphMatrixPrice (G e z)⁻¹ A ∧ ‖(G e z)⁻¹‖≤A)→
    (∀e:I,∀i j,∀k:ℕ,k≤2→∀z∈W,‖iteratedFDeriv ℝ k (fun w=>G e w i j) z‖≤B)→
    (∀e:I,∀x∈U,j e x∈W→
      0<stationaryGraphPressure (G e) (P e) (j e x) ∧
      chartB (G e) (j e x) (n e x) (n e x)= -1 ∧
      (∀w,chartB (G e) (j e x) (n e x) (fderiv ℝ (j e) x w)=0) ∧
      actualGraphImmersionMaximalGauge (G e) (j e) (n e) x=0 ∧
      chartB (G e) (j e x) (n e x) (eAxis 0)<0)→
    (∀e:I,∀z∈W,|T e z 0|≤ε e ∧ ‖T e z‖≤D ∧ 0≤scale e z ∧ scale e z≤C)→
    (∀e:I,∀x∈U,j e x∈W→0<stationaryGraphPressure (G e) (P e) (j e x)→
      |nativeLapse e x|=scale e (j e x)*|chartB (G e) (j e x) (n e x) (T e (j e x))|)→
    (∀a>0,∃η>0,∀e:I,ε e<η→∀x∈U,|h e x|≤a)→
    ∃r>0,ball p r⊆U ∧ ∃m>0,∃M≥1,∀tol>0,∃η>0,∀e:I,ε e<η→∀x∈ball p r,
      j e x∈W ∧ m≤stationaryGraphPressure (G e) (P e) (j e x) ∧
      |nativeLapse e x|<tol ∧
      |chartB (G e) (j e x) (n e x) (graphActualTemporalObserver (G e) (axisRead 0) (j e x))|≤M:=by
  intro j P n ep hs gs amb bounds geo Tprice exactNb small
  obtain ⟨r,rp,rU,m,mp,pay⟩:=
    c30rTod5_the_same_physical_extreme_roofs_of_all_admitted_sharp_solutions_pay_their_small_time_leg_and_three_small_slopes_and_killing_lapse_uniformly
      ε G h T U Uo p hp W Wo pW B A b l D B0 A0 bp lp D0 ν νp
      ep hs gs amb bounds geo (fun e z hz=>⟨(Tprice e z hz).1,(Tprice e z hz).2.1⟩) small
  let M:=max 1 ((4*A/Real.sqrt m)/Real.sqrt l)
  refine ⟨r,rp,rU,m,mp,M,le_max_left _ _,?_⟩
  intro tol tp
  have Cp:0<C:=zero_lt_one.trans_le C1
  let a:=min 1 (tol/C)
  have ap:0<a:=lt_min one_pos (div_pos tp Cp)
  obtain ⟨η,ηp,late⟩:=pay a ap
  refine ⟨η,ηp,?_⟩
  intro i ii x hx
  obtain ⟨zW,Px,slopes,kill⟩:=late i ii x hx
  have p0:m≤stationaryGraphPressure (G i) (P i) (j i x):=
    (c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure (G i) (h i) x) ▸ Px
  have ppos:=mp.trans_le p0
  have aW:=amb i (j i x) zW
  have det:IsUnit (G i (j i x)).det:=
    isUnit_iff_ne_zero.mpr (aW.1.trans_lt (neg_lt_zero.mpr νp)).ne
  refine ⟨zW,p0,?_,?_⟩
  · rw [exactNb i x (rU hx) zW ppos]
    calc
      _≤C*|chartB (G i) (j i x) (n i x) (T i (j i x))|:=
        mul_le_mul_of_nonneg_right (Tprice i (j i x) zW).2.2.2 (abs_nonneg _)
      _<C*a:=mul_lt_mul_of_pos_left kill Cp
      _≤tol:=by
        rw [mul_comm]
        exact (le_div_iff₀ Cp).mp (min_le_right 1 (tol/C))
  · exact (c30rTod5_the_actual_fixed_alpha_time_observer_angle_is_paid_by_the_same_limited_slope_and_true_pressure
      (G i) (h i) x A m l A0 mp lp det aW.2.2.2.2.2.1 aW.2.2.2.2.1 Px
      (fun j=>(slopes j).trans (min_le_left _ _))).trans (le_max_right _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_fixed_alpha_comparison_window_pays_all_native_base_lapse_tolerances_and_its_original_time_angle_before_any_late_root
