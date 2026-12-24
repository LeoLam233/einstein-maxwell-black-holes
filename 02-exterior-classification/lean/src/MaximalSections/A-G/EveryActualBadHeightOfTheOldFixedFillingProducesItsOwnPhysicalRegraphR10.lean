import C30RTod5TheCenteredBadLapseRoomKeepsItsActualQuotientPointsR3
import C30RTod5TheSameFilledZeroHasActualCenteredMaximalShapeInItsOldTiltTubeR5
import C30RTod5TheSameOldWeightedGraphsBoundTheirPhysicalUnitNormalOnEveryNativePatchR4
import C30RLead14FiniteTiltPaysGeometryR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section

variable {B : Type*} [PseudoMetricSpace B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]

attribute [local irreducible] actualFillingPair4 actualFillingCompactADMPhysicalResidual
  ActualFillingNativeADMAtlas.metricAt actualFillingADMShiftMatrix
  c30rTod5ActualCenteredStationaryMetric c30rTod5ActualCenteredBadRoomRead
  stationaryGraphNormalCoord stationaryGraphPressure

set_option maxHeartbeats 1000000 in
set_option diagnostics true in
/-- Produce the whole geometric input of the highest-bad-height
argument from the finite solutions of the same temporal ADM
filling. In particular the actual original graph angles buy the
tilted pressure; no positive lower original lapse, uniform
stationary slope, limiting graph or limit equation is assumed. -/
theorem c30rTod5_any_actual_old_filling_bad_height_has_its_own_true_centered_maximal_regraph_on_the_same_stationary_orbits
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (T : Set ℝ) (Tc : IsCompact T) (lo hi : ℝ) (LH : lo≤hi)
    (t : ℕ→ℝ) (tT : ∀ n,t n∈T) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ℝ) (uC : ∀ n,Continuous (u n))
    (uc : ∀ n p,ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target)
    (H : ∀ n x,u n x∈Icc lo hi)
    (P : ∀ n,D.pressureAdmissible (t n) (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A D (t n) (u n)=0)
    (p : B) (h : ℝ) (i : ℕ→ℕ) (q : ℕ→B) (il : Tendsto i atTop atTop)
    (move : Tendsto (fun n=>(q n,u (i n) (q n))) atTop (𝓝 (p,h)))
    (bad : Tendsto (fun n=>actualFillingCenteredNativeLapse A D (t (i n)) (q n)
      (u (i n)∘(A.chart (q n)).symm)) atTop (𝓝 0)) :
    let L := fun n x=>actualFillingCenteredNativeLapse A D (t n) x (u n∘(A.chart x).symm)
    Nonempty (C30RLead14PhysicalBadRoom u L i q p h) := by
  intro L
  let e := A.chart p
  let x := e p
  have Pe : p∈e.source := A.memSource p
  have xe : x∈e.target := e.map_source Pe
  have Tem (t : ℝ) (y : SpaceModel) (Y : y∈e.target) :
      ((D.metricAt t p (actualFillingNativeADMRead p y))⁻¹) 0 0<0 := by
    have E : (actualAxisRepack (actualFillingNativeADMRead p y)).2=y := by
      simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    rw [c30rTod5_the_actual_ADM_family_preserves_its_original_clock_square_in_every_native_room
      A D _ _ _ (by rwa [E]),E]
    exact time p y Y
  obtain ⟨R⟩ := c30rTod5_the_true_old_filled_metric_constructs_its_own_centered_affine_regular_tube_on_the_same_orbit
    A D Lor p x xe s (Tem s x xe)
  let b := R.r/2
  have b0 : 0<b := half_pos R.rp
  let K := closedBall x b
  let f := c30rTod5ActualCenteredBadRoomRead e p b
  let O := ball (0:SpaceModel) b
  have o0 : (0:SpaceModel)∈O := mem_ball_self b0
  let U := c30rTod5CenteredNativeADMTiltTube s R.r
  have Uo : IsOpen U := c30rTod5_actual_centered_native_ADM_tilt_tube_is_open _ _
  let G := fun t=>c30rTod5ActualCenteredStationaryMetric (D.metricAt t p) x
  have u0 : (s,0)∈U := by
    change (s,(actualAxisRepack (0:SpaceTimeModel)).2)∈ball (s,(0:SpaceModel)) R.r
    rw [map_zero,Prod.snd_zero]
    exact mem_ball_self R.rp
  have symmetric (t : ℝ) (z : SpaceTimeModel) : (G t z).transpose=G t z :=
    c30rTod5_centered_actual_metric_keeps_symmetry_even_on_unused_total_values (D.metricAt t p) x z
  have dt (z : ℝ×SpaceTimeModel) (Z : z∈U) : (G z.1 z.2).det<0 :=
    (R.physical z Z).2.2.1
  have lf (z : ℝ×SpaceTimeModel) (Z : z∈U) :
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b) :=
    (R.physical z Z).2.2.2.1
  have WTime (z : ℝ×SpaceTimeModel) (Z : z∈U) :
      chartB (G z.1) z.2 (actualAxisRepack.symm (1,R.v)) (actualAxisRepack.symm (1,R.v))<0 :=
    (R.physical z Z).2.2.2.2.1.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos R.dp))
  have stat : ∃ g : SpaceModel→Matrix Ix4 Ix4 ℝ,∀ z∈(fun z=>(s,z)) ⁻¹' U,
      G s z=g (actualAxisRepack z).2 := by
    refine ⟨fun y=>D.metricAt s p (actualFillingNativeADMRead p (x+y)),?_⟩
    intro z Z
    exact (R.physical (s,z) Z).2.1
  obtain ⟨_,_,read,_⟩ := c30rTod5_the_centered_true_bad_room_reader_has_no_altered_labels_on_its_retained_ball
    e p Pe b b0 R.source
  have inside (y : SpaceModel) (Y : y∈O) : x+y∈K := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm,show x+y-x=y from by abel]
    simpa only [dist_zero_right] using (mem_ball.mp Y).le
  obtain ⟨_,M,_,M0,normal⟩ :=
    c30rTod5_one_fixed_old_fill_and_its_actual_height_bounds_produce_the_true_coordinate_normal_bound_before_positive_stationary_lapse
      A D Lor time T Tc lo hi LH t tT u uC uc H P Z p K (isCompact_closedBall _ _) R.source
  apply c30rTod5_a_native_centered_tilted_room_discharges_the_actual_global_bad_event_without_extending_its_metric
    u L e p Pe b b0 R.source i q h move bad
  intro read₀ q₀ u₀ L₀ qL hL _
  apply c30rTod5_the_actual_finite_original_graphs_produce_their_own_tilted_bad_lapse_room
    (fun n y=>u n (f y)) (fun n y=>L n (f y)) i (fun n=>e (q n)-x) h qL hL
    G U Uo R.jet dt symmetric lf (t∘i) s (ts.comp il) u0 R.v WTime stat O isOpen_ball o0
    R.a M R.δ R.ap.le M0 R.dp
  filter_upwards [(ts.comp il).eventually (Metric.ball_mem_nhds s R.rp)] with n tn
  intro y Y w z sl ν
  let j := actualGraphTiltedRepackImmersion w
  let u₀ := fun z : SpaceModel=>u (i n) (e.symm (x+z))-h
  let j₀ := actualGraphTiltedRepackImmersion u₀
  let p₀ := actualGraphVerticalPhysicalSlope u₀
  let N₀ := stationaryGraphNormalCoord (G (t (i n))) p₀
  have E : w=ᶠ[𝓝 y] u₀ := (isOpen_ball.eventually_mem Y).mono (fun z Z=>by
    change u (i n) (f z)-h=u (i n) (e.symm (x+z))-h
    have qread : f z=e.symm (x+z) := read z (ball_subset_closedBall Z)
    rw [qread])
  have J : j=ᶠ[𝓝 y] j₀ := E.mono (fun z Z=>by
    change actualAxisRepack.symm (w z,z)=actualAxisRepack.symm (u₀ z,z)
    rw [Z])
  have zEq : z=j₀ y := J.eq_of_nhds
  have pEq : sl z=p₀ (j₀ y) := by
    funext a
    change horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack (j y)).2) a=
      horizonWrittenDualVector (fderiv ℝ u₀ (actualAxisRepack (j₀ y)).2) a
    simp only [j,j₀,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply,E.fderiv_eq]
  let G₀ := G (t (i n))
  have N : ν z=N₀ (j₀ y) := by
    unfold ν N₀ stationaryGraphNormalCoord stationaryGraphPressure
    rw [pEq,zEq]
    rfl
  obtain ⟨wS,geom⟩ := c30rTod5_the_same_filled_maximal_zero_produces_its_actual_centered_maximal_shape_and_unchanged_physical_normal
    A D p x s (t (i n)) h R (mem_ball.mp tn) (u (i n)) (uc (i n)) (P (i n)) (Z (i n))
  obtain ⟨U₀,B₀,max,vRead,Lread⟩ := geom y Y
  have thisU : (t (i n),z)∈U := zEq.symm ▸ U₀
  have Sym : (G₀ z).transpose=G₀ z := symmetric _ _
  have D₀ : IsUnit (G₀ z).det := isUnit_iff_ne_zero.mpr (dt _ thisU).ne
  have Pos : 0<stationaryGraphPressure G₀ sl z := by
    unfold stationaryGraphPressure at B₀ ⊢
    rw [pEq,zEq]
    exact B₀
  obtain ⟨_,_,_,_,Nprice,n0,_,_⟩ := normal (i n) (x+y) (inside y Y)
  have nP : actualGraphWrittenCoordinateBound M (ν z) := (N.trans vRead).symm ▸ Nprice
  have nF : 0<ν z 0 := (congrArg (fun b : SpaceTimeModel=>b 0) (N.trans vRead)).symm ▸ n0
  have nU : chartB G₀ z (ν z) (ν z)= -1 :=
    actualGraph_written_same_physical_normal_is_unit G₀ sl z Sym D₀
      (by rw [Matrix.transpose_nonsing_inv,Sym]) Pos
  let W := actualAxisRepack.symm (1,R.v)
  have dfW : 0<fderiv ℝ (axisRead 0) z W := by
    rw [ContinuousLinearMap.fderiv]
    change 0<actualAxisRepack.symm (1,R.v) 0
    rw [(c30rLead14_actualAxisRepack_symm_reads_all_slots (1,R.v)).1]
    norm_num
  have dfN : 0<fderiv ℝ (axisRead 0) z (ν z) := by rwa [ContinuousLinearMap.fderiv]
  have Yroot : (actualAxisRepack z).2=y := by
    simp only [z,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
  have mt := (R.physical (t (i n),z) thisU).2.1
  change G₀ z=D.metricAt (t (i n)) p (actualFillingNativeADMRead p (x+(actualAxisRepack z).2)) at mt
  rw [Yroot] at mt
  have qread : graphActualClockSquare G₀ (axisRead 0) z = -((G₀ z)⁻¹) 0 0 :=
    c30rLead14_written_time_axis_square_is_the_true_inverse_slot G₀ z
  have entry := congrArg (fun A : Matrix Ix4 Ix4 ℝ=> -A⁻¹ 0 0) mt
  have Q : 0<graphActualClockSquare G₀ (axisRead 0) z :=
    (qread.trans entry).symm ▸ neg_pos.mpr (Tem (t (i n)) (x+y) (R.source (inside y Y)))
  obtain ⟨J₀,JF⟩ := lf (t (i n),z) thisU
  have ntime : chartB G₀ z (ν z) (ν z)<0 := nU.trans_lt (by norm_num)
  have wtime : chartB G₀ z W W<0 := WTime (t (i n),z) thisU
  have frame := c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame
    G₀ (axisRead 0) z (ν z) W D₀ Q J₀ JF ntime wtime dfN dfW
  have rp := c30rLead14_old_normal_repack_read_is_exactly_the_real_tilted_slope G₀ w y
  have prR : stationaryGraphPressure G₀ (c30rLead14OldGraphSlope w) z =
      stationaryGraphPressure G₀ sl z := rp.2.1
  have nR : stationaryGraphNormalCoord G₀ (c30rLead14OldGraphSlope w) z=ν z := rp.2.2
  have zReal : c30rLead14OldGraphEvent w y=z := rfl
  have price : C30RLead14OneActualOldGraphNormalPrice G₀ w R.v y R.a M R.δ := by
    refine ⟨Sym,D₀,?_,(R.physical _ thisU).2.2.2.2.2,?_,
      (R.physical _ thisU).2.2.2.2.1,?_⟩
    · rw [zReal,prR]
      exact Pos
    · rw [zReal,nR]
      exact nP
    · rw [zReal,nR]
      exact frame
  have Max : actualGraphImmersionMaximalGauge G₀ j (ν∘j) y=0 :=
    (c30rLead14_original_maximal_gauge_is_a_two_jet_of_its_own_germ
      G₀ j j₀ (ν∘j) (N₀∘j₀) y J N).trans max
  have lRead : L (i n) (f y)= -chartB G₀ z (ν z) (eAxis 0) := by
    have qread : f y=e.symm (x+y) := read y (ball_subset_closedBall Y)
    rw [qread,N,zEq]
    exact Lread.symm
  exact ⟨((wS.contDiffAt (isOpen_ball.mem_nhds Y)).congr_of_eventuallyEq E),price,thisU,Max,lRead⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_any_actual_old_filling_bad_height_has_its_own_true_centered_maximal_regraph_on_the_same_stationary_orbits
