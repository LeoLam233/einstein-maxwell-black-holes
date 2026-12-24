import C30RTod5EveryAlreadySolvedSmallPhysicalExtremeRoofOnOneTrueSharpRoomHasUniformlyVanishingSlopesAndOriginalKillingPairingWithoutChoosingASecondGraph

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix Metric ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The small physical slopes and nonzero conormal pressure bound the same
regular normal's time component, hence its angle to the actual time observer.
This does not require the original Killing field itself to be timelike. -/
theorem c30rTod5_the_actual_fixed_alpha_time_observer_angle_is_paid_by_the_same_limited_slope_and_true_pressure
    (G:Cov2)(h:V→ℝ)(x:V)(A m l:ℝ)(A0:0≤A)(mp:0<m)(lp:0<l):
    let z:=actualGraphTiltedRepackImmersion h x
    let P:=actualGraphVerticalPhysicalSlope h
    let n:=stationaryGraphNormalCoord G P z
    let Q:=graphActualClockSquare G (axisRead 0) z
    IsUnit (G z).det→(∀i j:Ix4,|(G z)⁻¹ i j|≤A)→l≤Q→
    m≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay h x)→
    (∀i:Ix3,|fderiv ℝ h x (endUnitAxis i)|≤1)→
    |chartB G z n (graphActualTemporalObserver G (axisRead 0) z)|≤
      (4*A/Real.sqrt m)/Real.sqrt l:=by
  intro z P n Q det row ql pr slope
  let a:=actualFillingTimeGraphConormal (P z)
  have read:(actualAxisRepack z).2=x:=by
    change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x
    rw [actualAxisRepack.apply_symm_apply]
  have sl(i:Ix3):|P z i|≤1:=by
    change |horizonWrittenDualVector (fderiv ℝ h (actualAxisRepack z).2) i|≤1
    rw [read]
    change |(actualGraphFullJetDisplay h x).2.2 i|≤1
    rw [actualGraph_same_regraph_actual_slope_in_Appendix_axis]
    exact slope i
  have av(i:Ix4):|a i|≤1:=by
    refine Fin.cases ?_ (fun j:Ix3=>?_) i
    · norm_num [a,actualFillingTimeGraphConormal]
    · simpa only [a,actualFillingTimeGraphConormal,Fin.cases_succ,abs_neg] using sl j
  have sum:|(G z)⁻¹.mulVec a 0|≤4*A:=by
    change |∑i:Ix4,(G z)⁻¹ 0 i*a i|≤4*A
    calc
      _≤∑i:Ix4,|(G z)⁻¹ 0 i*a i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_i:Ix4,A:=Finset.sum_le_sum (fun i _=>by
        rw [abs_mul]
        simpa only [mul_one] using mul_le_mul (row 0 i) (av i) (abs_nonneg _) A0)
      _=_:=by norm_num [Ix4,Finset.sum_const,nsmul_eq_mul]
  have pm:m≤stationaryGraphPressure G P z:=
    (c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure G h x) ▸ pr
  have pos:0<stationaryGraphPressure G P z:=mp.trans_le pm
  have t₀:|n 0|≤4*A/Real.sqrt m:=by
    have nr:n 0= -((G z)⁻¹.mulVec a 0)/Real.sqrt (stationaryGraphPressure G P z):=
      actualFilling_true_normal_same_full_conormal_raised G P z 0
    rw [nr,abs_div,abs_neg,abs_of_pos (Real.sqrt_pos.mpr pos)]
    exact (div_le_div_of_nonneg_right sum (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr mp) (Real.sqrt_le_sqrt pm))
  have qp:0<Q:=lp.trans_le ql
  have v:=c30rTod5_the_temporal_observer_of_the_actual_written_clock_pairs_with_the_full_same_clock_covector
    G (axisRead 0) z n det qp
  rw [v,(axisRead 0).fderiv,abs_div,abs_neg,abs_of_pos (Real.sqrt_pos.mpr qp)]
  change |n 0|/Real.sqrt Q≤_
  exact (div_le_div_of_nonneg_right t₀ (Real.sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr lp) (Real.sqrt_le_sqrt ql))

/-- One common cusp estimate and one bound on the true physical cube-root
normalization give the tolerance for every already-solved root, together
with the true fixed-alpha time angle needed on that same comparison rim. -/
theorem c30rTod5_the_same_admitted_extreme_roofs_pay_their_fixed_comparison_angles_and_original_native_lapses_with_one_threshold
    {I:Type*}(ε:I→ℝ)(G:I→Cov2)(h:I→V→ℝ)(T:I→E→E)
    (W:Set E)(p:V)(nativeLapse:I→V→ℝ)(scale:I→E→ℝ)
    (A l C:ℝ)(A0:0≤A)(lp:0<l)(C1:1≤C):
    let j:=fun e=>actualGraphTiltedRepackImmersion (h e)
    let P:=fun e=>actualGraphVerticalPhysicalSlope (h e)
    let n:=fun e x=>stationaryGraphNormalCoord (G e) (P e) (j e x)
    (∀e:I,∀z∈W,IsUnit (G e z).det ∧ (∀i j:Ix4,|(G e z)⁻¹ i j|≤A) ∧
      l≤graphActualClockSquare (G e) (axisRead 0) z ∧ 0≤scale e z ∧ scale e z≤C)→
    (∀e:I,∀x:V,j e x∈W→0<stationaryGraphPressure (G e) (P e) (j e x)→
      |nativeLapse e x|=scale e (j e x)*|chartB (G e) (j e x) (n e x) (T e (j e x))|)→
    (∃r>0,∃m>0,∀a>0,∃η>0,∀e:I,ε e<η→∀x∈ball p r,
      j e x∈W ∧ m≤actualGraphNativeFullJetPressure (G e) (actualGraphFullJetDisplay (h e) x) ∧
      (∀i:Ix3,|fderiv ℝ (h e) x (endUnitAxis i)|≤a) ∧
      |chartB (G e) (j e x) (n e x) (T e (j e x))|<a)→
    ∃r>0,∃M≥1,∀tol>0,∃η>0,∀e:I,ε e<η→∀x∈ball p r,
      j e x∈W ∧ |nativeLapse e x|<tol ∧
      |chartB (G e) (j e x) (n e x) (graphActualTemporalObserver (G e) (axisRead 0) (j e x))|≤M:=by
  intro j P n ready exactNb measure
  obtain ⟨r,rp,m,mp,pay⟩:=measure
  let M:=max 1 ((4*A/Real.sqrt m)/Real.sqrt l)
  refine ⟨r,rp,M,le_max_left _ _,?_⟩
  intro tol hp
  have Cp:0<C:=zero_lt_one.trans_le C1
  let a:=min 1 (tol/C)
  have ap:0<a:=lt_min one_pos (div_pos hp Cp)
  obtain ⟨η,ηp,all⟩:=pay a ap
  refine ⟨η,ηp,?_⟩
  intro e ee x xx
  obtain ⟨zx,Px,slope,kill⟩:=all e ee x xx
  obtain ⟨det,row,q,sp,sC⟩:=ready e (j e x) zx
  have Ppos:0<stationaryGraphPressure (G e) (P e) (j e x):=
    mp.trans_le ((c30rTod5_the_written_old_graph_pressure_is_its_own_native_full_jet_pressure (G e) (h e) x) ▸ Px)
  refine ⟨zx,?_,?_⟩
  · rw [exactNb e x zx Ppos]
    calc
      _≤C*|chartB (G e) (j e x) (n e x) (T e (j e x))|:=
        mul_le_mul_of_nonneg_right sC (abs_nonneg _)
      _<C*a:=mul_lt_mul_of_pos_left kill Cp
      _≤tol:=by
        have t:min 1 (tol/C)≤tol/C:=min_le_right _ _
        rw [mul_comm]
        exact (le_div_iff₀ Cp).mp t
  · exact (c30rTod5_the_actual_fixed_alpha_time_observer_angle_is_paid_by_the_same_limited_slope_and_true_pressure
     (G e) (h e) x A m l A0 mp lp det row q Px (fun i=>(slope i).trans (min_le_left _ _))).trans (le_max_right _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_fixed_alpha_time_observer_angle_is_paid_by_the_same_limited_slope_and_true_pressure
#print axioms EMClassification.Tod4.c30rTod5_the_same_admitted_extreme_roofs_pay_their_fixed_comparison_angles_and_original_native_lapses_with_one_threshold
