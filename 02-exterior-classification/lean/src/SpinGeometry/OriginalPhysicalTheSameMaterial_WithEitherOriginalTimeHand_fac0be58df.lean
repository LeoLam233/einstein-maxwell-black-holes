import C30RSeatSpin.OriginalPhysicalTheSameSignedStationaryClockGivesTheVerySameAbsoluteNativeAngleAndPaysTheOtherActualReferenceClock
import C30RSeatSpin.OriginalPhysicalTheSameMaterialUnitNormalTransfersItsMeasuredAbsolutePriceToItsOwnCenteredNativeRimAngleR2

/-! The actual material angle of the SAME unit graph normal first
gives the angle against the same native affine clock. For either
original time hand this directly supplies the zero reference clock
of the retained native comparison. The returned unsigned native
normal contribution is also the input for the second reference. -/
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

theorem c30rTod2_the_actual_material_observer_of_the_same_graph_has_the_exact_unsigned_native_time_angle_and_pays_its_zero_reference
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (r : ℝ) (u : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (ad : (F.nativeSharp r).pressureAdmissible 0 u)
    (p : B) (y : V) (Y : y∈(A.chart p).target)
    (σ : ℝ) (s : σ^2=1) :
    let w := u∘(A.chart p).symm
    let x := (A.chart p).symm y
    let z := actualGraphTiltedRepackImmersion w y
    let G := (F.nativeSharp r).metricAt 0 p
    let α := (axisRead 0 : E→ℝ)
    let β := fun a : E=>σ*α a
    ∀ (R : C30RTod2ActualScaledRimObservationReader G β z)
      (J : V→L[ℝ]E) (I : V≃L[ℝ]V)
      (n : E) (m : ℝ),
      (∀ v,R.I (J v)=fderiv ℝ (actualGraphTiltedRepackImmersion w) y (I v)) →
      chartB R.g R.x n n= -1 →
      (∀ v,chartB R.g R.x n (J v)=0) →
      -chartB R.g R.x n (graphActualTemporalObserver R.g R.t R.x)∈Ioc 0 m →
      0<graphActualClockSquare G α z ∧
        |chartB G z (R.I n) (graphActualTemporalObserver G α z)|≤m ∧
      ((F.nativeSharp r).registerSameHeight 0 u UC ad).writtenFixedComparisonAngle (fun _=>0) x (A.chart x x)≤m := by
  intro w x z G α β R J I n m slots un orth angle
  let z₀ := actualFillingNativeADMRead p y
  have read : G z=F.G r p y := by
    have space : (actualAxisRepack z).2=y := by
      change (actualAxisRepack (actualAxisRepack.symm (w y,y))).2=y
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have h : G z=G z₀ := by
      unfold G ActualFillingNativeADMAtlas.metricAt
      rw [space]
      simp only [z₀,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact h.trans (F.nativeSharpReadsAllOriginalMetricSlots r 0 p y)
  have inv : IsUnit (G z).det := isUnit_iff_ne_zero.mpr (read.symm ▸ (F.negative r p y Y).ne)
  have sym : (G z).transpose=G z := read.symm ▸ F.symmetric r p y Y
  obtain ⟨pos,_,pair⟩ :=
    c30rTod5_the_same_physical_comparison_clock_supplies_its_positive_regular_dual_square_and_measured_angle_without_a_second_temporality_assumption
      R.g G R.t β R.x z R.I R.η R.scalePos R.inverse inv sym R.timePos R.metric R.sameClock
  have αd : DifferentiableAt ℝ α z := (axisRead 0).differentiableAt
  obtain ⟨square,_,sign⟩ :=
    c30rTod2_the_true_unit_time_hand_of_the_original_clock_changes_only_the_sign_of_its_observer_and_not_the_actual_measured_angle
      G α z (R.I n) σ αd s
  have pos₀ : 0<graphActualClockSquare G α z := square ▸ pos
  have measured : |chartB G z (R.I n) (graphActualTemporalObserver G β z)|≤m := by
    rw [←abs_neg,←pair n,abs_of_pos angle.1]
    exact angle.2
  have native : |chartB G z (R.I n) (graphActualTemporalObserver G α z)|≤m := sign ▸ measured
  let u₀ : B→ℝ := fun _=>0
  have clock0 : c30rTod5TrueComparisonClock (u₀∘(A.chart p).symm) 0=α := by
    funext a
    simp [c30rTod5TrueComparisonClock,u₀,α]
  exact ⟨pos₀,native,
    c30rTod2_the_actual_position_and_same_graph_tangent_of_a_measured_rim_normal_give_its_own_centered_native_weighted_angle
      A F r u u₀ UC (fun _=>contDiffOn_const) ad p y Y 0 β R J I slots n un orth m
        (clock0.symm ▸ native)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_actual_material_observer_of_the_same_graph_has_the_exact_unsigned_native_time_angle_and_pays_its_zero_reference
