import C30RSeatSpin.OriginalPhysicalTheSameMarkedCompactFillingContinuesFromOnlyItsTruePositiveRimMeasurementsR2
import C30RSeatSpin.OriginalPhysicalTheSameInstalledCanonicalCapKeepsItsOwnAbsoluteRadiusInAllFourReflectedCoefficientsR2
import C30RTod5TheActualInterpolatedDoubleKeepsItsOwnRawAndModelReflectionAcrossAllRoomsR3
import C30RTod5TheGeometricSignedRoomReflectionIsTheSameStationaryActionInEverySelectedChartR5
import C30RSeatSpin.OriginalPhysicalTheLiteralFilledReflectionKeepsBothMeasuredClockPressuresAndTheirActualComparisonAngleR2
import C30RTod5SharpContactContinuationR2

/-! The true copy exchange is produced from the literal canonical
cap and raw joins of the actual installed family. Its normalized
maximal graphs (including a later reference chosen at any actual
parameter) are even by actual graph uniqueness, and therefore the
reflected angles belong to those very same graphs. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix MeasureTheory ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {M S I T E : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance c30rTod2ActualInstalledCanonicalEvenReflectionOrbitChart : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace

/-- Same canonical model and filled family, same signed copy exchange,
same old and moving heights, and the exact original centered observer
angle. It is not necessary to price the reflected sphere separately. -/
theorem c30rTod2_the_literal_original_canonical_filling_in_the_common_continuation_atlas_produces_its_same_native_reflection_and_even_solved_graphs_and_comparison_angles
    (N : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    {K : Set Q} (d : K→ℝ)
    [T2Space (ActualFillingDouble d)] [CompactSpace (ActualFillingDouble d)]
    [Nonempty (ActualFillingDouble d)] [PreconnectedSpace (ActualFillingDouble d)]
    [MeasurableSpace (ActualFillingDouble d)] [BorelSpace (ActualFillingDouble d)]
    [SecondCountableTopology (ActualFillingDouble d)]
    (A : ActualFillingOriginalInteriorAndTerminalCharts d Q T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (R : C30RTod5ActualSameTruncationShellRoster A L I) (J : Set ℝ)
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R J)
    (P : C30RTod5OriginalAngularCapSeed R J)
    (model : ∀ j,W.model j=P.producesIntrinsicCaps.writtenModel j)
    (old : Bool×Q) (terminal : T) :
    let X := ActualFillingDouble d
    let C := A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel X := C.sameChartedSpace d
    let ρ := actualFillingDoubleReflect d
    let Z := W.actualWholePhysicalFill old terminal
    ∀ (A' : ActualSpatialMetricAtlas X) (F : C30RTod5ActualSameFillingSharpFamily A')
      (j : X→C30RTod5SignedFillIndex H T) [IsFiniteMeasure A'.volume],
      (∀ x,A'.chart x=C.chart (j x)) →
      (∀ s∈J,∀ x y,F.G s x y=Z.actualTensor s (j x) y) →
      ∀ (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target),
      (∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A'.chart p) (A'.chart p).source) →
      (∀ s∈J,∀ p y,y∈(A'.chart p).target→∃ B : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (B u) (B v)) →
      (∀ s∈J,∃ p,F.G s p (A'.chart p p) 0 0<0) →
      (∀ s∈J,C30RTod5TrueStationarySpatialAction A' (F.nativeSharp s) 0 ρ) ∧
      (∀ s∈J,∀ x₀ u,C30RTod5ActualNormalizedSharpZero F x₀ s u→∀ x,u (ρ x)=u x) ∧
      ∀ s∈J,∀ r∈J,∀ x₀ y₀ u w,
        ∀ (U : C30RTod5ActualNormalizedSharpZero F x₀ s u)
          (V : C30RTod5ActualNormalizedSharpZero F y₀ r w),
          let uc := fun p=>(contMDiffOn_iff_contDiffOn.mp (U.1.comp_contMDiffOn (he p))).of_le
            (show (2:ℕ∞ω)≤∞ by simp)
          let M := (F.nativeSharp s).registerSameHeight 0 u uc U.2.2.1
          ∀ x,M.writtenFixedComparisonAngle w x (A'.chart x x)=
            M.writtenFixedComparisonAngle w (ρ x) (A'.chart (ρ x) (ρ x)) := by
  intro X C cC ρ Z A' F j finite chart field he hq lor outer
  letI : T2Space Q := H.actualOutsideOrbitT2
  letI : ChartedSpace SpaceModel X := cC
  letI : IsManifold CutModel ∞ X := C.sameDoubleIsManifold d
  letI : IsFiniteMeasure A'.volume := finite
  let e := A.repackedNativeReflection L
  have action (s : ℝ) (hs : s∈J) :
      C30RTod5TrueStationarySpatialAction A' (F.nativeSharp s) 0 ρ := by
    have modelRead := c30rTod2_the_true_installed_canonical_models_pay_their_actual_signed_radius_reflection_input_in_all_original_rooms
      P W.model model s hs
    have original := W.actualCompleteFillingReflection old terminal s hs modelRead
    refine e.reflects_the_same_filled_physical_metric_in_each_selected_chart Z s hs ?_ A' (F.nativeSharp s) 0 j chart ?_
    · intro x
      obtain ⟨i,Xi⟩ := C.cover x
      exact ⟨i,Xi,original i x Xi⟩
    · intro p y Y
      exact (F.nativeSharpReadsAllOriginalMetricSlots s 0 p y).trans (field s hs p y)
  have inv : Involutive ρ := (actualFillingDouble_reflection_is_continuous_involution d).2
  have even (s : ℝ) (hs : s∈J) (x₀ : X) (u : X→ᵇℝ) (U : C30RTod5ActualNormalizedSharpZero F x₀ s u) :
      ∀ x,u (ρ x)=u x := by
    have fLor (p : X) (y : SpaceModel) (Y : y∈(A'.chart p).target) :
        ∃ B : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
          actualFillingPair4 ((F.nativeSharp s).metricAt 0 p (actualFillingNativeADMRead p y)) a b=
          graphMinkowskiPair (B a) (B b) := by
      rw [F.nativeSharpReadsAllOriginalMetricSlots]
      exact lor s hs p y Y
    obtain ⟨p,Bp⟩ := outer s hs
    have anchor : chartB ((F.nativeSharp s).metricAt 0 p)
        (actualFillingNativeADMRead p (A'.chart p p)) (eAxis 0) (eAxis 0)<0 := by
      rw [chartB_eval,F.nativeSharpReadsAllOriginalMetricSlots]
      simpa [eAxis] using Bp
    exact c30rTod5_the_same_two_physical_copies_and_their_true_signed_reflection_force_the_actual_finite_maximal_graph_even
      A' (F.nativeSharp s) 0 ρ (action s hs) inv he hq u U.1 U.2.2.1 U.2.2.2 fLor ⟨p,anchor⟩
  refine ⟨action,even,?_⟩
  intro s hs r hr x₀ y₀ u w U V
  have uc (p : X) : ContDiffOn ℝ 2 (u∘(A'.chart p).symm) (A'.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (U.1.comp_contMDiffOn (he p))).of_le (by simp)
  have wc (p : X) : ContDiffOn ℝ 2 (w∘(A'.chart p).symm) (A'.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (V.1.comp_contMDiffOn (he p))).of_le (by simp)
  intro uc₀ M x
  exact (c30rTod2_the_same_actual_reflection_preserves_both_measured_clock_pressures_and_the_normalized_comparison_angle
    A' (F.nativeSharp s) 0 ρ (action s hs) u w uc wc U.2.2.1
    (even s hs x₀ u U) (even r hr y₀ w V) x x (A'.memSource x)).2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_literal_original_canonical_filling_in_the_common_continuation_atlas_produces_its_same_native_reflection_and_even_solved_graphs_and_comparison_angles

