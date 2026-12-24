import C30RTod5TheSameWholeFixedAlphaRoofFamilyPaysOnePhysicalComparisonWindowForAllTolerancesAndAllItsAdmittedRootsR2
import C30RTod5TheSameExtremeAmbientProductKeepsItsActualPhysicalPullAndEveryLocalJetBeforeTheNativeMaximalityReadR2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- The Gaussian measurement and the stationary product used by the compact
equation are readings of one actual open spacetime room. Thus all estimates
of the first measurement apply to that very maximal graph, in particular
to its original comparison lapse. -/
theorem c30rTod5_the_true_gaussian_two_jet_and_temporal_prices_pass_to_every_exact_stationary_read_of_the_same_extreme_root_family
    {I:Type*}(Qe:ActualNormalizedErnstPotentials H)(ε s:I→ℝ)(X:ℝ→E→M)(Y:I→E→M)
    (T:ℝ→E→E)(h:I→V→ℝ)(nativeLapse:I→V→ℝ)(U:Opens V)(p:V)(hp:p∈U)
    (W:Opens E)(pW:actualAxisRepack.symm (0,p)∈W)
    (η B A m l D C ν:ℝ)(B0:0≤B)(A0:0≤A)(mp:0<m)(lp:0<l)(D0:0≤D)(C1:1≤C)(νp:0<ν):
    let G:=fun ε s=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
    let K:=fun e=>restMassActualNativeSpacetimeTensorPull (Y e) (c30rGlobalSharpTensor Qe (s e))
    let j:=fun e=>actualGraphTiltedRepackImmersion (h e)
    let P:=fun e=>actualGraphVerticalPhysicalSlope (h e)
    let n:=fun e x=>stationaryGraphNormalCoord (K e) (P e) (j e x)
    let scale:=fun e z=>(c30rGlobalL Qe (s e) (Y e z))^(1/3:ℝ)
    (∀e:I,ε e∈Ioo (0:ℝ) η ∧ s e∈Icc (0:ℝ) 1)→
    (∀e:I,EqOn (X (ε e)) (Y e) W)→
    (∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε s z i j) W) ∧
      (∀i j:Ix4,∀k:ℕ,k≤2→∀z∈W,‖iteratedFDeriv ℝ k (fun w=>G ε s w i j) z‖≤B) ∧
      ∀z∈W,(G ε s z).det≤ -ν ∧ (G ε s z).transpose=G ε s z ∧
        (∃L:E≃L[ℝ]E,∀v w,chartB (G ε s) z v w=graphMinkowskiPair (L v) (L w)) ∧
        G ε s z 0 0≤ -m ∧ l≤graphActualClockSquare (G ε s) (axisRead 0) z ∧
        graphMatrixPrice (G ε s z)⁻¹ A ∧ ‖(G ε s z)⁻¹‖≤A ∧
        |T ε z 0|≤ε ∧ ‖T ε z‖≤D ∧ 0≤c30rGlobalL Qe s (X ε z) ∧
        (c30rGlobalL Qe s (X ε z))^(1/3:ℝ)≤C)→
    (∀e:I,ContDiffOn ℝ ∞ (h e) U)→
    (∀e:I,∀x∈U,j e x∈W→
      0<stationaryGraphPressure (K e) (P e) (j e x) ∧
      chartB (K e) (j e x) (n e x) (n e x)= -1 ∧
      (∀v,chartB (K e) (j e x) (n e x) (fderiv ℝ (j e) x v)=0) ∧
      actualGraphImmersionMaximalGauge (K e) (j e) (n e) x=0 ∧
      chartB (K e) (j e x) (n e x) (eAxis 0)<0)→
    (∀e:I,∀x∈U,j e x∈W→0<stationaryGraphPressure (K e) (P e) (j e x)→
      |nativeLapse e x|=scale e (j e x)*|chartB (K e) (j e x) (n e x) (T (ε e) (j e x))|)→
    (∀a>0,∃η'>0,∀e:I,ε e<η'→∀x∈U,|h e x|≤a)→
    ∃r>0,ball p r⊆U ∧ ∃m₀>0,∃M₀≥1,∀tol>0,∃η'>0,∀e:I,ε e<η'→∀x∈ball p r,
      j e x∈W ∧ m₀≤stationaryGraphPressure (K e) (P e) (j e x) ∧
      |nativeLapse e x|<tol ∧
      |chartB (K e) (j e x) (n e x) (graphActualTemporalObserver (K e) (axisRead 0) (j e x))|≤M₀:=by
  intro G K j P n scale admitted events ambient hs geo Nb small
  have transport(e:I):=c30rTod5_the_genuine_extreme_event_reread_keeps_the_same_four_metric_all_local_jets_and_the_physical_Killing_column
    (c30rGlobalSharpTensor Qe (s e)) (X (ε e)) (Y e) W (events e) (T (ε e))
  have eq(e:I)(z:E)(hz:z∈W):G (ε e) (s e) z=K e z:=(transport e).1 hz
  have source(e:I):=ambient (ε e) (admitted e).1 (s e) (admitted e).2
  have ks(e:I)(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>K e z i j) W:=
    (transport e).2.1 i j ((source e).1 i j)
  have bd(e:I)(i j:Ix4)(n:ℕ)(nn:n≤2)(z:E)(hz:z∈W):
      ‖iteratedFDeriv ℝ n (fun a=>K e a i j) z‖≤B:=by
    rw [←(transport e).2.2.1 i j n z hz]
    exact (source e).2.1 i j n nn z hz
  have kn(e:I)(z:E)(hz:z∈W):
      (K e z).det≤ -ν ∧ (K e z).transpose=K e z ∧
      (∃L:E≃L[ℝ]E,∀v w,chartB (K e) z v w=graphMinkowskiPair (L v) (L w)) ∧
      (Real.sqrt m)^2≤ -K e z 0 0 ∧ l≤graphActualClockSquare (K e) (axisRead 0) z ∧
      graphMatrixPrice (K e z)⁻¹ A ∧ ‖(K e z)⁻¹‖≤A:=by
    obtain ⟨neg,sym,⟨L,hL⟩,nt,dual,inv,norm,_,_,_,_⟩:=(source e).2.2 z hz
    refine ⟨?_,?_,⟨L,?_⟩,?_,?_,?_,?_⟩
    · rw [←eq e z hz];exact neg
    · rw [←eq e z hz];exact sym
    · intro v w
      simpa only [chartB_eval,←eq e z hz] using hL v w
    · rw [Real.sq_sqrt mp.le,←eq e z hz]
      linarith only [nt]
    · unfold graphActualClockSquare graphActualClockGradient
      rw [←eq e z hz]
      exact dual
    · rw [←eq e z hz];exact inv
    · rw [←eq e z hz];exact norm
  have ts(e:I)(z:E)(hz:z∈W):|T (ε e) z 0|≤ε e ∧ ‖T (ε e) z‖≤D ∧
      0≤scale e z ∧ scale e z≤C:=by
    obtain ⟨_,_,_,_,_,_,_,small,bound,Lp,Lb⟩:=(source e).2.2 z hz
    refine ⟨small,bound,?_,?_⟩
    · dsimp only [scale]
      rw [←events e hz]
      exact Real.rpow_nonneg Lp _
    · dsimp only [scale]
      rw [←events e hz]
      exact Lb
  exact c30rTod5_one_true_fixed_alpha_comparison_window_pays_all_native_base_lapse_tolerances_and_its_original_time_angle_before_any_late_root
    ε K h (fun e=>T (ε e)) nativeLapse scale U U.isOpen p hp W W.isOpen pW B A (Real.sqrt m) l D C ν
    B0 A0 (Real.sqrt_pos.mpr mp) lp D0 C1 νp (fun e=>(admitted e).1.1) hs ks kn bd geo ts Nb small

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_gaussian_two_jet_and_temporal_prices_pass_to_every_exact_stationary_read_of_the_same_extreme_root_family
