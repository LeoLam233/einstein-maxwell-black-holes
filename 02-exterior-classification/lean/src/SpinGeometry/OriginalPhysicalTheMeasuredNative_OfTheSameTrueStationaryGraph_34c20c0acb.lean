import C30RSeatSpin.OriginalPhysicalTheSameMaterialFiniteObserverPaysItsExactNativeZeroReferenceClockWithEitherOriginalTimeHand

/-! An already transported measured normal at the native graph
has the same unsigned comparison angle as the registered normal.
The true native tangent columns, not a fresh choice of future
normal or a presumed time hand, identify it. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {B : Type*} [TopologicalSpace B] [ChartedSpace V B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

theorem c30rTod2_a_true_native_unit_normal_to_the_same_graph_measures_exactly_the_absolute_registered_affine_angle
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (r : ℝ) (u : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (ad : (F.nativeSharp r).pressureAdmissible 0 u) (p : B) :
    let y := A.chart p p
    let h := u∘(A.chart p).symm
    let j := actualGraphTiltedRepackImmersion h
    let z := j y
    let G := (F.nativeSharp r).metricAt 0 p
    let α := (axisRead 0 : E→ℝ)
    0<graphActualClockSquare G α z →
    ∀ n : E,chartB G z n n= -1 →
      (∀ v,chartB G z n (fderiv ℝ j y v)=0) →
      |((F.nativeSharp r).registerSameHeight 0 u UC ad).writtenFixedComparisonAngle
          (fun _=>0) p y|=
        |chartB G z n (graphActualTemporalObserver G α z)| := by
  intro y h j z G α time n unit orth
  have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
  have yx : (A.chart p).symm y=p := (A.chart p).left_inv (A.memSource p)
  have hy : DifferentiableAt ℝ h y :=
    ((UC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp)
  have yz : (actualAxisRepack z).2=y := by
    change (actualAxisRepack (actualAxisRepack.symm (h y,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  let z₀ := actualFillingNativeADMRead p y
  have st : G z=G z₀ := by
    simp only [G,z₀,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,yz,
      ContinuousLinearEquiv.apply_symm_apply]
  have read : G z=F.G r p y := st.trans (F.nativeSharpReadsAllOriginalMetricSlots r 0 p y)
  have inv : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (read.symm ▸ (F.negative r p y Y).ne)
  have sym : (G z).transpose=G z := read.symm ▸ F.symmetric r p y Y
  have sl : ∀ a,actualGraphVerticalPhysicalSlope h a=actualFillingNativeGraphSlope A u p a := by
    intro a
    funext i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis h (actualAxisRepack a).2 i
  have row : actualFillingNativeGraphSlope A u p z=actualFillingNativeGraphSlope A u p z₀ := by
    funext i
    change fderiv ℝ h (actualAxisRepack z).2 (endUnitAxis i)=
      fderiv ℝ h (actualAxisRepack z₀).2 (endUnitAxis i)
    rw [yz]
    simp only [z₀,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have press : 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z := by
    unfold stationaryGraphPressure
    rw [sl z,row,st]
    exact ad p y Y
  let R : C30RTod2ActualScaledRimObservationReader G α z :=
    ⟨G,α,z,ContinuousLinearEquiv.refl ℝ E,1,zero_lt_one,inv,time,fun _ _=>rfl,fun _=>by simp⟩
  have price := (c30rTod2_the_same_scaled_unit_normal_and_true_graph_transition_give_the_actual_native_normal_up_to_sign_and_exactly_its_rim_angle
    G α h y hy R (fderiv ℝ j y) (ContinuousLinearEquiv.refl ℝ V) sym inv press (fun _=>rfl) n unit orth).2 α
  let w : B→ℝ := fun _=>0
  have c : c30rTod5TrueComparisonClock (w∘(A.chart p).symm) 0=α := by
    funext a
    simp [c30rTod5TrueComparisonClock,w,α]
  have eq := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
      A F r u w UC (fun _=>contDiffOn_const) ad p y Y (h y) 0
  change ((F.nativeSharp r).registerSameHeight 0 u UC ad).writtenFixedComparisonAngle w ((A.chart p).symm y)
    (A.chart ((A.chart p).symm y) ((A.chart p).symm y))=
      -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z)
        (graphActualTemporalObserver G (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) 0) z) at eq
  rw [yx,c] at eq
  change |((F.nativeSharp r).registerSameHeight 0 u UC ad).writtenFixedComparisonAngle w p y|=_
  rw [eq,abs_neg]
  exact price

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_a_true_native_unit_normal_to_the_same_graph_measures_exactly_the_absolute_registered_affine_angle
