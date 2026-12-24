import C30RSeatSpin.OriginalPhysicalTheSameMeasuredScaledNormalAndItsThreeLiteralGraphTangentsFixTheNativeNormalAngleR2
import C30RSeatSpin.OriginalPhysicalTheActualLateReferenceClockAndItsTrueRimProduceTheOriginalCoreObservationsThroughoutTheRelativeBandR2

/-! The scaled measured unit normal in a physical rim writer need
not be named with the sign used by the native ADM coframe.  The same
actual graph derivative identifies them up to their true time hand.
Its absolute comparison angle therefore bounds precisely the
centered scalar consumed in the native compact continuation. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

theorem c30rTod2_the_actual_position_and_same_graph_tangent_of_a_measured_rim_normal_give_its_own_centered_native_weighted_angle
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (u w : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target)
    (c : ℝ) (β : SpaceTimeModel→ℝ) :
    let h := u∘(A.chart p).symm
    let x := (A.chart p).symm y
    let z := actualGraphTiltedRepackImmersion h y
    let G := (F.nativeSharp s).metricAt 0 p
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    ∀ (V : C30RTod2ActualScaledRimObservationReader G β z)
      (j : SpaceModel→L[ℝ]SpaceTimeModel) (J : SpaceModel≃L[ℝ]SpaceModel)
      (same : ∀ v,V.I (j v)=fderiv ℝ (actualGraphTiltedRepackImmersion h) y (J v))
      (n : SpaceTimeModel) (unit : chartB V.g V.x n n= -1)
      (normal : ∀ v,chartB V.g V.x n (j v)=0) (m : ℝ),
      |chartB G z (V.I n) (graphActualTemporalObserver G θ z)|≤m →
      ((F.nativeSharp s).registerSameHeight 0 u UC P).writtenFixedComparisonAngle w x (A.chart x x)≤m := by
  intro h x z G θ V j J same n unit normal m price
  have yZ : (actualAxisRepack z).2=y := by
    change (actualAxisRepack (actualAxisRepack.symm (h y,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  let z₀ := actualFillingNativeADMRead p y
  have ez : G z=G z₀ := by
    simp only [G,z₀,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,yZ,
      ContinuousLinearEquiv.apply_symm_apply]
  have base : G z₀=F.G s p y := F.nativeSharpReadsAllOriginalMetricSlots s 0 p y
  have sy : (G z).transpose=G z := by rw [ez,base]; exact F.symmetric s p y Y
  have d : IsUnit (G z).det := by
    rw [ez,base]
    exact isUnit_iff_ne_zero.mpr (F.negative s p y Y).ne
  have hx : DifferentiableAt ℝ h y :=
    ((UC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
  have slope : ∀ q,actualGraphVerticalPhysicalSlope h q=actualFillingNativeGraphSlope A u p q := by
    intro q
    funext i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis h (actualAxisRepack q).2 i
  have row : actualFillingNativeGraphSlope A u p z=actualFillingNativeGraphSlope A u p z₀ := by
    funext i
    change fderiv ℝ (u∘(A.chart p).symm) (actualAxisRepack z).2 (endUnitAxis i)=
      fderiv ℝ (u∘(A.chart p).symm) (actualAxisRepack z₀).2 (endUnitAxis i)
    rw [yZ]
    simp only [z₀,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have positive : 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z := by
    unfold stationaryGraphPressure
    rw [slope z,row,ez]
    exact P p y Y
  obtain ⟨_,pair⟩ :=
    c30rTod2_the_same_scaled_unit_normal_and_true_graph_transition_give_the_actual_native_normal_up_to_sign_and_exactly_its_rim_angle
      G β h y hx V j J sy d positive same n unit normal
  have ab : |chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z)
      (graphActualTemporalObserver G θ z)|≤m := (pair θ).trans_le price
  have eq := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
    A F s u w UC WC P p y Y (h y) c
  change ((F.nativeSharp s).registerSameHeight 0 u UC P).writtenFixedComparisonAngle w x (A.chart x x)=
    -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z)
      (graphActualTemporalObserver G θ z) at eq
  rw [eq]
  exact (neg_le_abs _).trans ab

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_actual_position_and_same_graph_tangent_of_a_measured_rim_normal_give_its_own_centered_native_weighted_angle
