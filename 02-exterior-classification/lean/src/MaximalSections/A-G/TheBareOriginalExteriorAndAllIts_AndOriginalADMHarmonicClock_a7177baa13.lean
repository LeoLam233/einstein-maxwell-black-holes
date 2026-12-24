import C30RTod5TheBarePhysicalExteriorProducesOneMatchedSpacetimeWithItsActualThreeModelsInstalledOnEveryCofinalCompactDoubleR2
import C30RTod5TheActualADMReceiptAndNativeHarmonicTimeRetainTheVerySameOriginalCanonicalErnstTripleR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The exact same original canonical primitive drives all later
positive-parameter spacetime tensors and the original harmonic
registration. There is no independent potential or choice of hand. -/
theorem c30rTod5_the_bare_original_spacetime_uses_the_exact_same_canonical_potential_triple_for_its_actual_ADM_and_its_whole_true_physical_filling
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃ Q₀:ActualNormalizedErnstPotentials H,∃ adm:RestActualOriginalPhysicalEndReceipt H τ,
      adm.orientation=Q₀.o ∧ adm.electric=Q₀.a ∧ adm.magnetic=Q₀.b ∧ adm.twist=Q₀.ψ ∧
      (∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
      (e:∀i:I,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×Y i))
      (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
      (J₀:∀i:I,ℝ→Y i→M),
      (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm U J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀ ∧
      ∃ (p₀:Bool×OrbitSpace H.flow H.outside)(j₀:(Σ j:Option I,C30RTod5SharpRimAngle Y j)),
        C30RTod5TheSameClockOwnsItsExactCofinalPhysicalFillingFamily adm U J₀ Q₀ p₀ j₀ :=by
  obtain ⟨Q₀,adm,hand,E,B,T,lip,zero⟩:=
    the_bare_original_input_produces_one_canonical_Ernst_and_one_actual_ADM_receipt_writing_the_same_three_original_fields_and_clock H τ
  exact ⟨Q₀,adm,hand,E,B,T,lip,zero,c30rTod5_the_actual_marked_original_exterior_builds_one_matched_clock_and_all_its_real_cofinal_caps_over_its_own_native_angular_roster core z₀ adm Q₀⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_bare_original_spacetime_uses_the_exact_same_canonical_potential_triple_for_its_actual_ADM_and_its_whole_true_physical_filling
