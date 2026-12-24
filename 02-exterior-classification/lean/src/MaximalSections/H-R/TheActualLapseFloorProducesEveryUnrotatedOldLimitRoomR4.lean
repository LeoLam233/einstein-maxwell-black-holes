import C30RTod5OneTrueOldNativePressureChamberReturnsItsOriginalMaximalGermR2
import C30RTod5TheOldFixedFillPaysOneCenteredNativeLorentzTubeAtEachTrueBadOrbitR4
import C30RTod5TheActualPositiveLapsePaysTheNativeRoomR4
import C30RTod5TheSameOldWeightedGraphsBoundTheirPhysicalUnitNormalOnEveryNativePatchR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

private theorem c30rTod5_the_old_normal_price_in_one_real_affine_future_tilt
    (G : Cov2) (w : SpaceModel→ℝ) (y v : SpaceModel) (a b δ : ℝ) (δ0 : 0<δ)
    (h : let z := actualGraphTiltedRepackImmersion w y
      let sl := actualGraphVerticalPhysicalSlope w
      let n := stationaryGraphNormalCoord G sl z
      let W := actualAxisRepack.symm (1,v)
      (G z).transpose=G z ∧ IsUnit (G z).det ∧ ((G z)⁻¹) 0 0<0 ∧
      0<stationaryGraphPressure G sl z ∧
      (∀ i j,|G z i j|≤a) ∧ actualGraphWrittenCoordinateBound b n ∧ 0<n 0 ∧
      chartB G z W W≤ -δ^2 ∧
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ l r,chartB G z l r=graphMinkowskiPair (J l) (J r)) :
    C30RLead14OneActualOldGraphNormalPrice G w v y a b δ := by
  let z := actualGraphTiltedRepackImmersion w y
  let sl := actualGraphVerticalPhysicalSlope w
  let n := stationaryGraphNormalCoord G sl z
  let W := actualAxisRepack.symm (1,v)
  obtain ⟨S,D,T,P,A,B,N,WN,J,F⟩ := h
  have q0 : 0<graphActualClockSquare G (axisRead 0) z := by
    rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot]
    exact neg_pos.mpr T
  have Q0 : chartB G z n n= -1 :=
    actualGraph_written_same_physical_normal_is_unit G sl z S D
      (by rw [Matrix.transpose_nonsing_inv,S]) P
  have wdf : 0<fderiv ℝ (axisRead 0) z W := by
    rw [ContinuousLinearMap.fderiv]
    change 0<actualAxisRepack.symm (1,v) 0
    rw [(c30rLead14_actualAxisRepack_symm_reads_all_slots (1,v)).1]
    norm_num
  have ndf : 0<fderiv ℝ (axisRead 0) z n := by rwa [ContinuousLinearMap.fderiv]
  have frame := c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame G (axisRead 0) z n W
    D q0 J F (by rw [Q0]; norm_num) (WN.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos δ0))) ndf wdf
  have E := c30rLead14_old_normal_repack_read_is_exactly_the_real_tilted_slope G w y
  refine ⟨S,D,?_,A,?_,WN,?_⟩
  · rw [E.2.1]
    exact P
  · rw [E.2.2]
    exact B
  · rw [E.2.2]
    exact frame

variable {B : Type*} [PseudoMetricSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [CompactSpace B] [PreconnectedSpace B] [Nonempty B]

attribute [local irreducible] actualFillingPair4 actualFillingCompactADMPhysicalResidual
  ActualFillingNativeADMAtlas.metricAt actualFillingADMShiftMatrix

set_option diagnostics true in
/-- After the true stationary lapse floor has been recovered, the
very same bounded original old filling solutions return a native
smooth maximal germ in every original chart, including all points
where its Killing column is not timelike. Uniform limits of the
old heights and chart derivatives are not independent hypotheses
of this step. -/
theorem c30rTod5_one_old_fixed_filling_with_its_own_positive_lapse_and_bounded_heights_produces_all_original_stationary_limit_rooms
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (T : Set ℝ) (Tc : IsCompact T) (lo hi : ℝ) (LH : lo≤hi)
    (t : ℕ→ℝ) (tT : ∀ n,t n∈T) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ᵇℝ)
    (uc : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (H : ∀ n x,u n x∈Icc lo hi) (P : ∀ n,D.pressureAdmissible (t n) (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A D (t n) (u n)=0)
    (η : ℝ) (η0 : 0<η)
    (L : ∀ n x,η≤actualFillingCenteredNativeLapse A D (t n) x (u n∘(A.chart x).symm))
    (p : B) (x : SpaceModel) (X : x∈(A.chart p).target) :
    Nonempty (C30RLead14PhysicalStationaryLimitGerm A D s u p x) := by
  let e := A.chart p
  let a := fun n=>u n∘e.symm
  have Tem (t : ℝ) (y : SpaceModel) (Y : y∈e.target) :
      ((D.metricAt t p (actualFillingNativeADMRead p y))⁻¹) 0 0<0 := by
    have E : (actualAxisRepack (actualFillingNativeADMRead p y)).2=y := by
      simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    rw [c30rTod5_the_actual_ADM_family_preserves_its_original_clock_square_in_every_native_room
      A D _ _ _ (by rwa [E]),E]
    exact time p y Y
  obtain ⟨h,_,i,im,hiL⟩ := isCompact_Icc.tendsto_subseq (x:=fun n=>a n x) (fun n=>H n (e.symm x))
  let w := a∘i
  let t' := t∘i
  have ti : Tendsto t' atTop (𝓝 s) := ts.comp im.tendsto_atTop
  let U := C30RLead14ActualStationaryChartRoom A p
  let G := fun v=>D.metricAt v p
  obtain ⟨Uo,gs,gd,gt,gl⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor p
  obtain ⟨R⟩ := c30rTod5_the_true_old_filled_metric_constructs_its_own_centered_affine_regular_tube_on_the_same_orbit
    A D Lor p x X s (Tem s x X)
  let ρ := R.r/2
  have ρ0 : 0<ρ := half_pos R.rp
  let K := closedBall x ρ
  let V := ball x ρ
  have VC : V⊆e.target := ball_subset_closedBall.trans R.source
  obtain ⟨A₀,B,A0,B0,normals⟩ :=
    c30rTod5_one_fixed_old_fill_and_its_actual_height_bounds_produce_the_true_coordinate_normal_bound_before_positive_stationary_lapse
      A D Lor time T Tc lo hi LH t tT (fun n=>(u n:B→ℝ)) (fun n=>(u n).continuous)
      uc H P Z p K (isCompact_closedBall _ _) R.source
  let W := actualAxisRepack.symm (1,R.v)
  have st (t b : ℝ) (y : SpaceModel) : G t (actualAxisRepack.symm (b,y))=G t (actualFillingNativeADMRead p y) := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  have pr (t : ℝ) (Tn : dist t s<R.r) (y : SpaceModel) (Y : y∈V) (b : ℝ) :
      chartB (G t) (actualAxisRepack.symm (b,y)) W W≤ -R.δ^2 := by
    let q := (t,actualAxisRepack.symm ((0:ℝ),y-x))
    have Q : q∈c30rTod5CenteredNativeADMTiltTube s R.r := by
      change (t,(actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y-x))).2)∈ball (s,(0:SpaceModel)) R.r
      rw [ContinuousLinearEquiv.apply_symm_apply]
      apply mem_ball.mpr
      have B : ‖y-x‖<R.r := by
        have yr : dist y x<ρ := mem_ball.mp Y
        rw [dist_eq_norm] at yr
        exact yr.trans (half_lt_self R.rp)
      simpa only [Prod.dist_eq,max_lt_iff,dist_zero_right] using And.intro Tn B
    have eq := (R.physical q Q).2.1
    change c30rTod5ActualCenteredStationaryMetric (G t) x q.2=
      G t (actualFillingNativeADMRead p (x+(actualAxisRepack q.2).2)) at eq
    simp only [q,ContinuousLinearEquiv.apply_symm_apply,
      show x+(y-x)=y from by abel] at eq
    have metricRead : G t (actualAxisRepack.symm (b,y))=
        c30rTod5ActualCenteredStationaryMetric (G t) x q.2 := (st t b y).trans eq.symm
    have pairRead : chartB (G t) (actualAxisRepack.symm (b,y)) W W=
        chartB (c30rTod5ActualCenteredStationaryMetric (G t) x) q.2 W W := by
      simp only [chartB_eval,metricRead]
    rw [pairRead]
    exact (R.physical q Q).2.2.2.2.1
  have dfW (z : SpaceTimeModel) : 0<fderiv ℝ (axisRead 0) z W := by
    rw [ContinuousLinearMap.fderiv]
    change 0<actualAxisRepack.symm (1,R.v) 0
    rw [(c30rLead14_actualAxisRepack_symm_reads_all_slots (1,R.v)).1]
    norm_num
  have room : ∀ᶠ n in atTop,∀ y∈V,
      DifferentiableAt ℝ (w n) y ∧
      C30RLead14OneActualOldGraphNormalPrice (G (t' n)) (w n) R.v y A₀ B R.δ ∧
      let z := c30rLead14OldGraphEvent (w n) y
      let p := c30rLead14OldGraphSlope (w n)
      η≤ -chartB (G (t' n)) z (stationaryGraphNormalCoord (G (t' n)) p z) (eAxis 0) := by
    filter_upwards [ti.eventually (Metric.ball_mem_nhds s R.rp)] with n N
    intro y Y
    let z := actualGraphTiltedRepackImmersion (w n) y
    let g := G (t' n)
    let sl := actualGraphVerticalPhysicalSlope (w n)
    let ν := stationaryGraphNormalCoord g sl z
    have zp : (t' n,z)∈U := by
      change (actualAxisRepack z).2∈e.target
      simpa only [z,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply] using VC Y
    obtain ⟨Sy,Dy,Py,Ay,By,Fy,_,Lread⟩ := normals (i n) y (ball_subset_closedBall Y)
    obtain ⟨J,F⟩ := gl _ zp
    have bil (u v : SpaceTimeModel) : chartB g z u v=graphMinkowskiPair (J u) (J v) :=
      (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator g z u v Sy).symm.trans (F u v)
    have gt0 : (g z)⁻¹ 0 0<0 := by
      change (G (t' n) (actualAxisRepack.symm (w n y,y)))⁻¹ 0 0<0
      rw [st]
      exact Tem (t' n) y (VC Y)
    have E := c30rLead14_old_normal_repack_read_is_exactly_the_real_tilted_slope g (w n) y
    refine ⟨((uc (i n) p).contDiffAt (e.open_target.mem_nhds (VC Y))).differentiableAt (by simp),
      c30rTod5_the_old_normal_price_in_one_real_affine_future_tilt g (w n) y R.v A₀ B R.δ R.dp
       ⟨Sy,Dy,gt0,Py,Ay,By,Fy,pr (t' n) (mem_ball.mp N) y Y (w n y),J,bil⟩,?_⟩
    change η≤ -chartB g z (stationaryGraphNormalCoord g (c30rLead14OldGraphSlope (w n)) z) (eAxis 0)
    have sameNormal := E.2.2
    change stationaryGraphNormalCoord g (c30rLead14OldGraphSlope (w n)) z=ν at sameNormal
    change -chartB g z ν (eAxis 0)=
      actualFillingCenteredNativeLapse A D (t (i n)) (e.symm y) (u (i n)∘(A.chart (e.symm y)).symm) at Lread
    rw [sameNormal,Lread]
    exact L (i n) (e.symm y)
  obtain ⟨ell,m,M,m0,_,tail⟩ := c30rTod5_one_true_old_normal_book_and_a_positive_stationary_lapse_pay_the_unchanged_chart
    (G∘t') w R.v x ρ A₀ B R.δ η ρ0 A0 B0 R.dp η0 room
  let z := actualAxisRepack.symm (h,x)
  have X0 : (s,z)∈U := by
    change (actualAxisRepack z).2∈e.target
    simpa only [z,ContinuousLinearEquiv.apply_symm_apply] using X
  have tw : chartB (G s) z W W<0 :=
    (pr s (by simpa only [dist_self] using R.rp) x (mem_ball_self ρ0) h).trans_lt
      (neg_lt_zero.mpr (sq_pos_of_pos R.dp))
  obtain ⟨J,JF⟩ := gl _ X0
  have jf (u v : SpaceTimeModel) : chartB (G s) z u v=graphMinkowskiPair (J u) (J v) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G s) z u v (gt _ X0)).symm.trans (JF u v)
  have Q : 0<graphActualClockSquare (G s) (axisRead 0) z := by
    rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot,st]
    exact neg_pos.mpr (Tem s x X)
  obtain ⟨J',J'F,_,WPos⟩ := c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame
    (G s) (axisRead 0) z W W (isUnit_iff_ne_zero.mpr (gd _ X0).ne) Q J jf tw tw (dfW _) (dfW _)
  have J'pair (a b : SpaceTimeModel) : actualFillingPair4 (G s z) a b=graphMinkowskiPair (J' a) (J' b) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G s) z a b (gt _ X0)).trans (J'F a b)
  obtain ⟨R₁⟩ := c30rTod5_same_old_heights_and_true_normal_price_enter_one_compact_physical_R11_room
    G U Uo gs gd s h x X0 (gt _ X0) J' J'pair W tw WPos t' w ti hiL ρ m M ρ0 m0 ell tail
  obtain ⟨Q₁⟩ := c30rTod5_a_real_fixed_filling_positive_native_pressure_chamber_returns_its_own_original_limit_germ
    A D p x (u∘i) t' s ti (fun n p=>(uc (i n) p).of_le (by simp)) (fun n=>P (i n)) (fun n=>Z (i n))
    U Uo gs gd gt gl W ρ ρ0 VC ell (tail.mono (fun n T=>T.1)) R₁
  exact ⟨Q₁.returnToTheOriginalSequence i im.tendsto_atTop⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_old_fixed_filling_with_its_own_positive_lapse_and_bounded_heights_produces_all_original_stationary_limit_rooms
