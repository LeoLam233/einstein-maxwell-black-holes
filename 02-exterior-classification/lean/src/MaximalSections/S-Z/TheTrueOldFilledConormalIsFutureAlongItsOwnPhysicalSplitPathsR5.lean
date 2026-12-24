import C30RTod5TheOriginalFillingADMPathFieldsComeFromItsOwnCenteredPhysicalMetricR4
import C30RTod5SameCompactGraphClockOrientationR6
import C30RLead14OriginalStrictPressurePriceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [CompactSpace B] [PreconnectedSpace B] [Nonempty B]

/-- The actual native pressure condition already makes the
graph's defining function increase on every future timelike
velocity of its SAME filled shift metric. The orientation is
the old clock's true orientation, even when the Killing column
itself is spacelike; there is no independent conormal sign in
the physical path height estimate. -/
theorem c30rTod5_the_same_filled_graph_conormal_increases_on_its_actual_intrinsic_ADM_path_velocities
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ t p y,y∈(A.chart p).target→((D.metricAt t p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
      ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
    (s : ℝ) (u : B→ℝ) (us : ContMDiff CutModel RModel ∞ u) (P : D.pressureAdmissible s u)
    (p : B) (t : ℝ) (v : SpaceModel) (t0 : 0<t)
    (timep : filledADMShiftPair (c30rTod5ActualIntrinsicOldADMLapse A D p)
      (c30rTod5ActualIntrinsicOldADMSpatialMetric A D p) (c30rTod5ActualIntrinsicOldADMShift A D p)
      s (t,v) (t,v)<0) :
    0<t-actualStationaryRealTangent (mfderiv CutModel RModel u p v) := by
  let e := A.chart p
  let y := e p
  let w := u∘e.symm
  let z := actualFillingNativeADMRead p y
  let G := D.metricAt s p
  let sl := actualFillingNativeGraphSlope A u p
  let n := stationaryGraphNormalCoord G sl z
  let J := c30rTod5ActualCenteredADMChartDerivative A p
  let W := actualAxisRepack.symm (t,J v)
  let V := graphActualTemporalObserver G (axisRead 0) z
  let xg := (c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
    A D he hq (Lor 0) (time 0) cross).2.2
  have Ps : p∈e.source := A.memSource p
  have Y : y∈e.target := e.map_source Ps
  have eg : e.symm y=p := e.left_inv Ps
  have WT : chartB G z W W<0 := (xg p s (t,v) (t,v)) ▸ timep
  have UC (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (us.comp_contMDiffOn (he p))).of_le (by simp)
  let R := D.registerSameHeight s u UC P
  obtain ⟨_,positive,read⟩ :=
    c30rTod5_the_actual_compact_filled_height_has_one_future_physical_weighted_angle_on_its_whole_slice
      A D s u us.continuous UC P (time s) (Lor s)
  have angle : 1≤ -chartB G z n V := by
    have E := read p y Y
    change R.writtenOldAngle (e.symm y) (A.chart (e.symm y) (e.symm y)) = -chartB G z n V at E
    rw [←E,eg]
    exact positive p
  obtain ⟨gD,inv⟩ := actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y
  have U : IsUnit (G z).det := isUnit_iff_ne_zero.mpr gD.ne
  have gS : (G z).transpose=G z := by
    change (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
      D.metricAt s p (actualFillingNativeADMRead p y)
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
  have q0 : 0<graphActualClockSquare G (axisRead 0) z := by
    rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot]
    exact neg_pos.mpr (time s p y Y)
  have pp : 0<stationaryGraphPressure G sl z := P p y Y
  have nu : chartB G z n n= -1 := actualGraph_written_same_physical_normal_is_unit G sl z gS U inv pp
  have np : 0<fderiv ℝ (axisRead 0) z n := by
    have E := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G (axisRead 0) z n U
    change chartB G z n V= -(graphActualClockSquare G (axisRead 0) z)^(-(1/2):ℝ)*
      fderiv ℝ (axisRead 0) z n at E
    by_contra! B
    have H := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.rpow_pos_of_pos q0 (-(1/2):ℝ)).le) B
    linarith only [E,H,angle]
  have wp : 0<fderiv ℝ (axisRead 0) z W := by
    rw [ContinuousLinearMap.fderiv]
    change 0<actualAxisRepack.symm (t,J v) 0
    rw [(c30rLead14_actualAxisRepack_symm_reads_all_slots (t,J v)).1]
    exact t0
  obtain ⟨F,Fgeom⟩ := Lor s p y Y
  have F' (a b : SpaceTimeModel) : chartB G z a b=graphMinkowskiPair (F a) (F b) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b gS).symm.trans (Fgeom a b)
  obtain ⟨K,KG,KN,KW⟩ := c30rLead14_original_clock_positivity_produces_a_common_future_Lorentz_frame
    G (axisRead 0) z n W U q0 F F' (by rw [nu]; norm_num) WT np wp
  let δ := Real.sqrt (-chartB G z W W)
  have δ0 : 0<δ := Real.sqrt_pos.mpr (neg_pos.mpr WT)
  have δ2 : chartB G z W W=-δ^2 := by
    rw [show δ^2= -chartB G z W W from Real.sq_sqrt (neg_nonneg.mpr WT.le),neg_neg]
  have wf : 0< -chartB G z n W := δ0.trans_le
    (c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor G z n W K KG
      (fun a b=>c30rLead14_written_symm_of_same_matrix G z a b
        (fun i j=>(congrArg (fun H : Matrix Ix4 Ix4 ℝ=>H i j) gS).symm))
      nu KN KW δ δ0 δ2.le)
  have slit : sl z=(fun i=>fderiv ℝ w y (endUnitAxis i)) := by
    funext i
    change fderiv ℝ w (actualAxisRepack z).2 (endUnitAxis i)=_
    simp only [z,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have clock : chartB G z n W= -(t-fderiv ℝ w y (J v))/Real.sqrt (stationaryGraphPressure G sl z) := by
    unfold n
    rw [actualGraph_written_same_physical_normal_lowering G sl z gS U,slit]
    rw [c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
  have stp : 0<t-fderiv ℝ w y (J v) := by
    rw [clock,neg_div,neg_neg] at wf
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr pp)).mp wf
  have eD : MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) e p :=
    ((hq p).contMDiffAt (e.open_source.mem_nhds Ps)).mdifferentiableAt (by simp)
  have vD : MDifferentiableAt 𝓘(ℝ,SpaceModel) RModel w y :=
    (us.contMDiffAt.comp y ((he p).contMDiffAt (e.open_target.mem_nhds Y))).mdifferentiableAt (by simp)
  have eq : w∘e=ᶠ[𝓝 p]u :=
    (e.open_source.eventually_mem Ps).mono (fun q Q=>congrArg u (e.left_inv Q))
  have d' : fderiv ℝ w y (J v)=actualStationaryRealTangent (mfderiv CutModel RModel u p v) := by
    let f : B→SpaceModel := e
    have pD : MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) f p := eD
    have wD : MDifferentiableAt 𝓘(ℝ,SpaceModel) RModel w (f p) := vD
    have pointwise := mfderiv_comp_apply p wD pD v
    have E : (mfderiv 𝓘(ℝ,SpaceModel) RModel w y) (J v)=
        actualStationaryRealTangent (mfderiv CutModel RModel u p v) :=
      pointwise.symm.trans (DFunLike.congr_fun (eq.mfderiv_eq (I:=CutModel) (I':=RModel)) v)
    have E' : (show ℝ from (mfderiv 𝓘(ℝ,SpaceModel) RModel w y) (J v)) =
        actualStationaryRealTangent (mfderiv CutModel RModel u p v) :=
      congrArg (fun r : TangentSpace RModel (w y) => (show ℝ from r)) E
    rw [mfderiv_eq_fderiv] at E'
    exact E'
  rwa [d'] at stp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_filled_graph_conormal_increases_on_its_actual_intrinsic_ADM_path_velocities
