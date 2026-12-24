import C30RTod5OriginalFillingOwnAngleAtlasR4
import C30RTod5SameCompactGraphClockOrientationR6
import C30RTod5NativeStationaryWeightedRoomR4
import C30RTod5ActualOldGraphGeometryR8
import C30RTod5WeightedActualFixedExponent

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]

private theorem c30rTod5_the_old_clock_square_is_unchanged_by_the_unnormalized_height_origin
    (G : Cov2) (c : ℝ) (z : SpaceTimeModel) :
    graphActualClockSquare G (fun q=>axisRead 0 q+c) z=
      graphActualClockSquare G (axisRead 0) z := by
  have E : graphActualClockCovector (fun q=>axisRead 0 q+c) z=graphActualClockCovector (axisRead 0) z := by
    funext i
    unfold graphActualClockCovector chartPartial
    rw [((axisRead 0).hasFDerivAt.add_const c).fderiv,ContinuousLinearMap.fderiv]
  unfold graphActualClockSquare graphActualClockGradient
  rw [E]

attribute [local irreducible] ActualFillingNativeADMAtlas.metricAt actualFillingADMShiftMatrix
  chartB actualFillingCompactADMPhysicalResidual stationaryGraphNormalCoord

set_option diagnostics true in
/-- The weighted estimate is uniform over the genuine positive smooth
old graphs of one fixed filled stationary continuation. Its metric,
future unit normal and therefore its measured angle are those of the
same original graph, including when the Killing column is spacelike.
The only graph-independent input is the true causal height interval. -/
theorem c30rTod5_one_original_filling_and_its_true_height_bounds_pay_all_its_maximal_graph_angles
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (J : Set ℝ) (Jc : IsCompact J) (lo hi : ℝ) (lh : lo≤hi) :
    ∃ M≥1,∀ (s : ℝ),s∈J→∀ (u : B→ℝ) (uC : Continuous u)
      (uc : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target),
      (∀ x,u x∈Icc lo hi)→(P : D.pressureAdmissible s u)→
      actualFillingCompactADMPhysicalResidual A D s u=0 →
      let R := D.registerSameHeight s u (fun p=>(uc p).of_le (by simp)) P
      let v := fun p=>R.writtenOldAngle p (A.chart p p)
      (∀ p,1≤v p ∧ v p≤M) ∧
      ∀ p y,y∈(A.chart p).target→
        let w := u∘(A.chart p).symm
        let z := actualGraphTiltedRepackImmersion w y
        let G := D.metricAt s p
        v ((A.chart p).symm y)=
          -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z)
            (graphActualTemporalObserver G (fun z=>axisRead 0 z+(1-lo)) z) := by
  obtain ⟨α,β,Λ,α0,β0,Λ0,covered⟩ :=
    c30rTod5_one_fixed_original_fill_produces_the_uniform_weighted_price_for_its_entire_true_height_tube A D Lor time J Jc lo hi
  let c := 1-lo
  let B₀ := hi+c
  let a₀ := Λ^((1/2):ℝ)
  let K := c30rLead14OriginalWeightedConstant α β 1 Λ
  have B1 : 1≤B₀ := by dsimp only [B₀,c]; linarith only [lh]
  have K0 := c30rLead14_original_graph_universal_weight_constant_nonnegative α β 1 Λ α0 β0 zero_le_one Λ0
  obtain ⟨μ,μ₀,μfixed⟩ := weighted_angle_mu_existence a₀ B₀ K
    (Real.rpow_pos_of_pos Λ0 _) (zero_le_one.trans B1) K0
  let M : ℝ := Real.exp (Real.log 2+μ*Real.log B₀)
  have M1 : 1≤M := by
    dsimp only [M]
    rw [←Real.exp_zero]
    apply Real.exp_monotone
    exact add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg
      ((show (0:ℝ)≤8 by norm_num).trans μ₀) (Real.log_nonneg B1))
  refine ⟨M,M1,?_⟩
  intro s hs u uC uc H P Z R v
  have T (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      ((D.metricAt s p (actualFillingNativeADMRead p y))⁻¹) 0 0<0 := by
    have e : (actualAxisRepack (actualFillingNativeADMRead p y)).2=y := by
      rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    rw [c30rTod5_the_actual_ADM_family_preserves_its_original_clock_square_in_every_native_room A D _ _ _
      (by rwa [e]),e]
    exact time p y Y
  obtain ⟨vC,vge,_⟩ :=
    c30rTod5_the_actual_compact_filled_height_has_one_future_physical_weighted_angle_on_its_whole_slice
      A D s u uC (fun p=>(uc p).of_le (by simp)) P T (Lor s)
  obtain ⟨_,vr⟩ := R.the_global_old_angle_is_continuous_and_reads_its_same_original_graph_in_every_chart T
  let sig : B→ℝ := fun p=>u p+c
  let σ : SpaceTimeModel→ℝ := fun q=>axisRead 0 q+c
  have sigC : Continuous sig := uC.add continuous_const
  have sigB (p : B) : 1≤sig p ∧ sig p≤B₀ := by
    change 1≤u p+(1-lo) ∧ u p+(1-lo)≤hi+(1-lo)
    exact ⟨by linarith only [(H p).1],by linarith only [(H p).2]⟩
  have base (p : B) (z : SpaceTimeModel) : D.metricAt s p z=
      D.metricAt s p (actualFillingNativeADMRead p (actualAxisRepack z).2) := by
    simp only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  have angle (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      let w := u∘(A.chart p).symm
      let z := actualGraphTiltedRepackImmersion w y
      let G := D.metricAt s p
      v ((A.chart p).symm y)=
        -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z)
          (graphActualTemporalObserver G σ z) := by
    intro w z G
    have Spatial : (actualAxisRepack z).2=y := by
      simp only [z,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
    have g : G z=G (R.read p y) := by
      change (D.metricAt s p z)=(D.metricAt s p (actualFillingNativeADMRead p y))
      rw [base p z,Spatial]
    have sp : actualGraphVerticalPhysicalSlope w z=R.slope p (R.read p y) := by
      funext i
      change actualGraphVerticalPhysicalSlope w z i=
        actualFillingNativeGraphSlope A u p (actualFillingNativeADMRead p y) i
      change (horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack z).2)) i=
        (fderiv ℝ w (actualAxisRepack (actualFillingNativeADMRead p y)).2) (endUnitAxis i)
      rw [Spatial]
      simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
      unfold horizonWrittenDualVector
      rw [endUnitAxis_basis]
    have C : actualFillingOldWrittenHeightAngle G (actualGraphVerticalPhysicalSlope w) z=
        R.writtenOldAngle p y := by
      change actualFillingOldWrittenHeightAngle G (actualGraphVerticalPhysicalSlope w) z =
        actualFillingOldWrittenHeightAngle G (R.slope p) (R.read p y)
      unfold actualFillingOldWrittenHeightAngle stationaryGraphPressure
      simp only [g,sp]
    obtain ⟨_,_,gS,gTranspose,_⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor p
    have loc : (s,z)∈C30RLead14ActualStationaryChartRoom A p := by
      change (actualAxisRepack z).2∈(A.chart p).target
      rwa [Spatial]
    have Z0 : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (gS (s,z) loc).ne
    exact (vr p y Y).trans (C.symm.trans
      (c30rTod5_the_same_written_old_stationary_angle_is_the_actual_pairing_with_its_temporal_observer
        G (actualGraphVerticalPhysicalSlope w) z c (gTranspose (s,z) loc) Z0))
  have rooms (p : B) : Nonempty (C30RLead14OriginalWeightChart sig v p α β 1 Λ) := by
    obtain ⟨q,E⟩ := covered p
    obtain ⟨qS,pr⟩ := E.self_of_nhds
    let V := (A.chart q).target
    let z₀ := A.chart q p
    have zT : z₀∈V := (A.chart q).map_source qS
    let D₀ : Set SpaceTimeModel := (fun z=>(actualAxisRepack z).2) ⁻¹' V
    let G := D.metricAt s q
    let w := u∘(A.chart q).symm
    let j := actualGraphTiltedRepackImmersion w
    have vp (z : SpaceModel) : (actualAxisRepack (j z)).2=z := by
      simp only [j,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
    have map : MapsTo j V D₀ := fun z Z=>by
      change (actualAxisRepack (j z)).2∈V
      rwa [vp]
    have Dₒ : IsOpen D₀ := (A.chart q).open_target.preimage (continuous_snd.comp actualAxisRepack.continuous)
    obtain ⟨_,gJ,gDet,gSym,gLor⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor q
    have ds (z : SpaceTimeModel) (Z : z∈D₀) :
        (s,z)∈C30RLead14ActualStationaryChartRoom A q := Z
    have gc (a b : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z a b) D₀ :=
      (gJ a b).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ Z=>ds _ Z)
    have gu (z : SpaceTimeModel) (Z : z∈D₀) : IsUnit (G z).det :=
      isUnit_iff_ne_zero.mpr (gDet (s,z) (ds z Z)).ne
    have gg (z : SpaceTimeModel) (Z : z∈D₀) : (G z).transpose=G z := gSym (s,z) (ds z Z)
    have gl (z : SpaceTimeModel) (Z : z∈D₀) : ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB G z a b=graphMinkowskiPair (L a) (L b) := by
      obtain ⟨L,LL⟩ := gLor (s,z) (ds z Z)
      exact ⟨L,fun a b=>(c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b (gg z Z)).symm.trans (LL a b)⟩
    have sc : ContDiffOn ℝ 3 σ D₀ :=
      ((axisRead 0).contDiff.add contDiff_const).contDiffOn
    have st (z : SpaceTimeModel) (Z : z∈D₀) : 0<graphActualClockSquare G σ z := by
      change 0<graphActualClockSquare G (fun x=>axisRead 0 x+c) z
      rw [c30rTod5_the_old_clock_square_is_unchanged_by_the_unnormalized_height_origin,
        c30rLead14_written_time_axis_square_is_the_true_inverse_slot,show G z=D.metricAt s q z from rfl,
        base q z]
      exact neg_pos.mpr (T q _ Z)
    obtain ⟨_,U,Uo,Umap,nC,nh⟩ :=
      c30rTod5_the_filled_stationary_residual_pays_the_same_true_normal_and_maximal_immersion A D s u uc P Z Lor T q
    have jc : ContDiffOn ℝ ∞ j V :=
      (actualAxisRepack.symm.contDiff.contDiffOn (s:=Set.univ)).comp
        ((uc q).prodMk contDiff_id.contDiffOn) (fun _ _=>mem_univ _)
    have point : (A.chart q).symm z₀=p := (A.chart q).left_inv qS
    have ready : C30RLead14OriginalWeightedReserve G σ (j z₀) α β 1 Λ := by
      change C30RLead14OriginalWeightedReserve G σ (actualAxisRepack.symm (u ((A.chart q).symm z₀),z₀)) α β 1 Λ
      rw [point]
      exact pr s hs (u p) (H p) c
    refine c30rTod5_the_original_maximal_graph_pays_its_native_weight_chart_in_its_own_stationary_room sig v p
      V (A.chart q).open_target z₀ zT (A.chart q).symm point ((A.chart q).symm.continuousAt zT)
      G D₀ Dₒ gc gu gg gl σ sc st w (uc q) map α β 1 Λ
      (nC.comp jc Umap) (fun z Z=>⟨(nh z Z).1,(nh z Z).2.1,(nh z Z).2.2.2⟩)
      (zero_lt_one.trans_le (vge p)) ready ?_ (fun z Z=>angle q z Z)
    intro y _
    change u ((A.chart q).symm y)+c=axisRead 0 (actualAxisRepack.symm (u ((A.chart q).symm y),y))+c
    rfl
  have result := c30rTod5_actual_compact_maximal_graph_uses_one_prechosen_exponent_for_uniform_angles
    sig v sigC vC α β 1 Λ B₀ μ α0 β0 zero_le_one Λ0 μ₀ μfixed sigB vge rooms
  exact ⟨fun p=>⟨vge p,result p⟩,angle⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_original_filling_and_its_true_height_bounds_pay_all_its_maximal_graph_angles
