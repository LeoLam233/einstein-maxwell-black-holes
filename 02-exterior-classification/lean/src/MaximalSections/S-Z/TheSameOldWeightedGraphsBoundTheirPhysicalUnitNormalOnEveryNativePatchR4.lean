import C30RTod5WholeOldAngleFromOneFixedFillingR3
import C30RTod5OneCompactOriginalTemporalReservePaysAllStationaryHeightsR5
import C30RTod5TheSameFilledKillingLapseReadsEveryNativeChartAtEveryStationaryHeightR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]

private theorem c30rTod5_actual_old_written_graph_observer_pair_ignores_a_constant_clock_shift
    (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel) (c : ℝ)
    (S : (G z).transpose=G z) (D : IsUnit (G z).det) :
    -chartB G z (stationaryGraphNormalCoord G p z) (graphActualTemporalObserver G (axisRead 0) z)=
      -chartB G z (stationaryGraphNormalCoord G p z) (graphActualTemporalObserver G (fun x=>axisRead 0 x+c) z) := by
  have E := c30rTod5_the_same_written_old_stationary_angle_is_the_actual_pairing_with_its_temporal_observer G p z 0 S D
  simp only [add_zero] at E
  exact E.symm.trans
    (c30rTod5_the_same_written_old_stationary_angle_is_the_actual_pairing_with_its_temporal_observer G p z c S D)

attribute [local irreducible] actualFillingPair4 actualFillingCompactADMPhysicalResidual
  ActualFillingNativeADMAtlas.metricAt actualFillingADMShiftMatrix

set_option diagnostics true in
/-- The same actual zeroes of the OLD fixed doubled ADM problem
have uniformly bounded physical unit normals on each true native
coordinate patch. The written frame can have spacelike Killing
direction. In that case a bound on these normal components is not
yet a bound on the derivative of the stationary height. -/
theorem c30rTod5_one_fixed_old_fill_and_its_actual_height_bounds_produce_the_true_coordinate_normal_bound_before_positive_stationary_lapse
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (T : Set ℝ) (Tc : IsCompact T) (lo hi : ℝ) (LH : lo≤hi)
    (t : ℕ→ℝ) (tT : ∀ n,t n∈T)
    (u : ℕ→B→ℝ) (uC : ∀ n,Continuous (u n))
    (uc : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (H : ∀ n x,u n x∈Icc lo hi)
    (P : ∀ n,D.pressureAdmissible (t n) (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A D (t n) (u n)=0)
    (p : B) (K : Set SpaceModel) (Kc : IsCompact K) (KV : K⊆(A.chart p).target) :
    ∃ a b : ℝ,0≤a ∧ 0≤b ∧ ∀ n y,y∈K→
      let x := (A.chart p).symm y
      let w := u n∘(A.chart p).symm
      let G := D.metricAt (t n) p
      let z := actualGraphTiltedRepackImmersion w y
      let slope := actualGraphVerticalPhysicalSlope w
      let ν := stationaryGraphNormalCoord G slope z
      (G z).transpose=G z ∧ IsUnit (G z).det ∧ 0<stationaryGraphPressure G slope z ∧
      (∀ i j,|G z i j|≤a) ∧ actualGraphWrittenCoordinateBound b ν ∧
      0<ν 0 ∧ 0< -chartB G z ν (eAxis 0) ∧
      -chartB G z ν (eAxis 0)=actualFillingCenteredNativeLapse A D (t n) x (u n∘(A.chart x).symm) := by
  have Tem (t : ℝ) (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      ((D.metricAt t p (actualFillingNativeADMRead p y))⁻¹) 0 0<0 := by
    have e : (actualAxisRepack (actualFillingNativeADMRead p y)).2=y := by
      simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    rw [c30rTod5_the_actual_ADM_family_preserves_its_original_clock_square_in_every_native_room
      A D _ _ _ (by rwa [e]),e]
    exact time p y Y
  obtain ⟨M,M₁,angles⟩ :=
    c30rTod5_one_original_filling_and_its_true_height_bounds_pay_all_its_maximal_graph_angles
      A D Lor time T Tc lo hi LH
  obtain ⟨a,b,C,a0,b0,C0,bank⟩ :=
    c30rTod5_a_single_compact_native_temporal_reserve_pays_the_actual_old_observer_at_all_stationary_heights
      A D Lor Tem p T K Tc Kc KV
  let B₀ := Real.sqrt (2*(b+2*C^2))*M
  have M0 : 0≤M := zero_le_one.trans M₁
  refine ⟨a,B₀,a0,mul_nonneg (Real.sqrt_nonneg _) M0,?_⟩
  intro n y Y x w G z sl ν
  let V := graphActualTemporalObserver G (axisRead 0) z
  have sp : (actualAxisRepack z).2=y := by
    simp only [z,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
  have I : (t n,z)∈C30RLead14ActualStationaryChartRoom A p := by
    change (actualAxisRepack z).2∈(A.chart p).target
    rw [sp]
    exact KV Y
  obtain ⟨_,_,gd,gs,gl⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor p
  have gp : (G z).transpose=G z := gs _ I
  have N : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (gd _ I).ne
  have met : G z=G (actualFillingNativeADMRead p y) := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,sp,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  have slRead : sl z=actualFillingNativeGraphSlope A (u n) p (actualFillingNativeADMRead p y) := by
    funext i
    have R := actualGraph_same_regraph_actual_slope_in_Appendix_axis w (actualAxisRepack z).2 i
    change sl z i= fderiv ℝ w (actualAxisRepack z).2 (endUnitAxis i) at R
    rw [R,sp]
    change _=fderiv ℝ w (actualAxisRepack (actualFillingNativeADMRead p y)).2 (endUnitAxis i)
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have pr : 0<stationaryGraphPressure G sl z := by
    unfold stationaryGraphPressure
    rw [met,slRead]
    exact P n p y (KV Y)
  obtain ⟨Aprice,Bprice,Vprice⟩ := bank (t n) (tT n) y Y (w y)
  obtain ⟨J,F⟩ := gl _ I
  have f (l r : SpaceTimeModel) : chartB G z l r=graphMinkowskiPair (J l) (J r) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z l r gp).symm.trans (F l r)
  have Temp : 0<graphActualClockSquare G (axisRead 0) z := by
    rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot,met]
    exact neg_pos.mpr (Tem (t n) p y (KV Y))
  have Vu : chartB G z V V= -1 := actualGraph_temporalObserver_unit G (axisRead 0) z N Temp
  have inv : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,gp]
  have Nu : chartB G z ν ν= -1 :=
    actualGraph_written_same_physical_normal_is_unit G sl z gp N inv pr
  have gSym (i j : Ix4) : G z i j=G z j i := (congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A i j) gp).symm
  have flip : chartB G z ν V=chartB G z V ν := c30rLead14_written_symm_of_same_matrix G z ν V gSym
  have W := angles (t n) (tT n) (u n) (uC n) (uc n) (H n) (P n) (Z n)
  have W₀ := (W.1 x)
  have Kread := W.2 p y (KV Y)
  have aeq := c30rTod5_actual_old_written_graph_observer_pair_ignores_a_constant_clock_shift G sl z (1-lo) gp N
  have ap : 1≤ -chartB G z ν V ∧ -chartB G z ν V≤M := by
    change -chartB G z ν V=_ at aeq
    rw [aeq,←Kread]
    exact W₀
  have norm := c30rLead14_real_weighted_angle_pays_coordinate_price_for_its_normal
    G z V ν N gp ⟨J,f⟩ Vu Nu b C M M0 Vprice (fun i=>Bprice i i)
    (flip ▸ zero_le_one.trans ap.1) (flip ▸ ap.2)
  have actual := c30rTod5_the_centered_native_filled_lapse_is_the_measured_same_Killing_lapse_in_every_room_and_every_time_origin
    A D (t n) (u n) (fun b=>(uc n b).of_le (by simp)) (P n) p y (KV Y) 0
  have S : (fun b=>u n ((A.chart p).symm b)-0)=w := by funext b; simp only [w,Function.comp_apply,sub_zero]
  simp only [S] at actual
  have orient : 0<ν 0 := by
    have e := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G (axisRead 0) z ν N
    change chartB G z ν V= -(graphActualClockSquare G (axisRead 0) z)^(-(1/2):ℝ)*
      fderiv ℝ (axisRead 0) z ν at e
    rw [ContinuousLinearMap.fderiv] at e
    change chartB G z ν V= -(graphActualClockSquare G (axisRead 0) z)^(-(1/2):ℝ)*ν 0 at e
    by_contra! h
    have P₀ := mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (Real.rpow_pos_of_pos Temp (-(1/2):ℝ)).le) h
    linarith only [e,P₀,ap.1]
  exact ⟨gp,N,pr,Aprice,norm,orient,actual.2.1 ▸ actual.1,actual.2.1.symm⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_fixed_old_fill_and_its_actual_height_bounds_produce_the_true_coordinate_normal_bound_before_positive_stationary_lapse
