import C30RTod5OnePhysicalFutureColumnOrientsTheWholeTrueSharpGraphWithoutTemporalStationaryTimeR3
import C30RTod5TheMeasuredPhysicalAngleInEachBufferedRegionPaysTheSameNativeObserverRoomsR4
import C30RTod5TheTrueComparisonObserverKeepsEveryControlledOriginalRimAngleR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B] [PreconnectedSpace B]
  [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

/-- A genuinely temporal comparison clock which has the original
future sign gives a measured angle at least one for the SAME positive
filled graph, even when the written stationary time is not temporal.
The sign of the graph normal is supplied by its own connected filling
and genuine static-room entrance, not an assumption on the angle. -/
theorem c30rTod5_the_true_physical_future_column_orients_the_registered_comparison_angle_without_an_outer_angle_input
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s) (u w : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (L a) (L b))
    (initial : ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (c : ℝ) :
    let G := (F.nativeSharp s).metricAt 0 p
    let z := actualFillingNativeADMRead p y
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
    (0<graphActualClockSquare G θ z) → (0<fderiv ℝ θ z W) →
    let R := (F.nativeSharp s).registerSameHeight 0 u UC P
    let x := (A.chart p).symm y
    1≤R.writtenFixedComparisonAngle w x (A.chart x x) := by
  intro G z θ W qpos dθ R x
  let n := stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) z
  let V := graphActualTemporalObserver G θ z
  have gread : G z=F.G s p y := F.nativeSharpReadsAllOriginalMetricSlots s 0 p y
  have sy : (G z).transpose=G z := by rw [gread]; exact F.symmetric s p y Y
  have det : IsUnit (G z).det := by rw [gread]; exact isUnit_iff_ne_zero.mpr (F.negative s p y Y).ne
  have inv : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,sy]
  have pn : 0<stationaryGraphPressure G (actualFillingNativeGraphSlope A u p) z := P p y Y
  have nn : chartB G z n n = -1 :=
    actualGraph_written_same_physical_normal_is_unit G (actualFillingNativeGraphSlope A u p) z sy det inv pn
  have WW : chartB G z W W<0 := C.actualTimelike p y Y
  have VV : chartB G z V V = -1 := actualGraph_temporalObserver_unit G θ z det qpos
  have φ : 0<1-fderiv ℝ (u∘(A.chart p).symm) y (C.v p y) :=
    c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
      A F s C u UC P Lor initial p y Y 1 (C.v p y) WW WW
  have nW : chartB G z n W<0 := by
    have h : actualFillingNativeGraphSlope A u p z=
        fun i=>fderiv ℝ (u∘(A.chart p).symm) y (endUnitAxis i) := by
      funext i
      change fderiv ℝ (u∘(A.chart p).symm)
        (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2 (endUnitAxis i)=_
      rw [ContinuousLinearEquiv.apply_symm_apply]
    change chartB G z (stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) z) W<0
    rw [actualGraph_written_same_physical_normal_lowering G _ z sy det,h,
      c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
    change -(1-fderiv ℝ (u∘(A.chart p).symm) y (C.v p y)) /
      Real.sqrt (stationaryGraphPressure G (actualFillingNativeGraphSlope A u p) z)<0
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr φ) (Real.sqrt_pos.mpr pn)
  have WV : chartB G z W V<0 := by
    have h := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G θ z W det
    change chartB G z W V= -(graphActualClockSquare G θ z)^(-(1/2):ℝ)*fderiv ℝ θ z W at h
    rw [h]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.rpow_pos_of_pos qpos _)) dθ
  have sym (a b : SpaceTimeModel) : chartB G z a b=chartB G z b a :=
    c30rLead14_written_symm_of_same_matrix G z a b
      (fun i k=>(congrArg (fun T : Matrix Ix4 Ix4 ℝ=>T i k) sy).symm)
  let ℓ := Real.sqrt (-chartB G z W W)
  have ℓp : 0<ℓ := Real.sqrt_pos.mpr (neg_pos.mpr WW)
  have ℓ₂ : ℓ^2= -chartB G z W W := Real.sq_sqrt (neg_nonneg.mpr WW.le)
  let W₀ := ℓ⁻¹ • W
  have w₀ : chartB G z W₀ W₀ = -1 := by
    simp only [W₀,map_smul,_root_.smul_apply,smul_eq_mul]
    rw [show chartB G z W W= -(ℓ^2) from by linarith only [ℓ₂]]
    field_simp [ℓp.ne']
  have n₀ : 0< -chartB G z n W₀ := by
    simp only [W₀,map_smul,smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr ℓp) nW)
  have v₀ : 0< -chartB G z V W₀ := by
    simp only [W₀,map_smul,smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr ℓp) ((sym W V) ▸ WV))
  obtain ⟨I,f⟩ := Lor p y Y
  have bil (a b : SpaceTimeModel) : chartB G z a b=graphMinkowskiPair (I a) (I b) :=
    (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b sy).symm.trans
      ((congrArg (fun M : Matrix Ix4 Ix4 ℝ=>actualFillingPair4 M a b) gread).trans (f a b))
  have A₀ := (c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
    G z n W₀ V sy I bil nn w₀ VV n₀ v₀).1
  have R₀ := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
    A F s u w UC WC P p y Y 0 c
  change R.writtenFixedComparisonAngle w x (A.chart x x)=
    -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope (u∘(A.chart p).symm)) z) V at R₀
  have sameSlope : actualGraphVerticalPhysicalSlope (u∘(A.chart p).symm)=actualFillingNativeGraphSlope A u p := by
    funext q i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis (u∘(A.chart p).symm) (actualAxisRepack q).2 i
  rw [sameSlope] at R₀
  rw [R₀]
  exact A₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_physical_future_column_orients_the_registered_comparison_angle_without_an_outer_angle_input
