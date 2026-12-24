import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_REAL_TERMINAL_RHO_OF_THE_SMOOTHED_SECTION_DIRECTLY_PAYS_ITS_ORDINARY_MAXIMAL_RAY_EXCLUSIONS_AND_THE_DOUBLE_ANGULAR_HOMEOMORPHISM_WITH_BOTH_FOOT_READERS
import TOD4_TOD5_S1_ACTUAL_ONE_NATIVE_GAMMA_BAND_AND_ITS_REAL_SMOOTHED_HEIGHT_PRODUCE_THE_DISTINGUISHED_CLOSED_ACAUSAL_CUT_R21
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ActualS1NativeTerminalFinitePhysicalFace
variable [MeasurableSpace M][BorelSpace M]
open ClassificationInput

def nativeZeroGraph {H:ClassificationInput (M:=M) (S:=S)}{p:M}{t:ℝ}{y:SpaceModel}
    (A:ActualS1NativeTerminalFinitePhysicalFace H p t y):Set M:=
  {q|∃v:SpaceModel,(A.height v,v)∈A.F.source ∧ A.F (A.height v,v)=(extChartAt STModel A.m) q}

/-- Ordinary finite edge: exactly the producer's own level, inverse room, defining
function and null test are used. The only local restriction still to register is that
the interior points of this specific physical graph belong to the selected cut. -/
theorem the_actual_finite_face_taken_directly_from_the_source_native_S1_terminal_itself_excludes_every_attained_nonzero_ordinary_marked_return_to_that_same_ambient_acausal_closure
    {H:ClassificationInput (M:=M) (S:=S)}(core:Set H.outside)
    (C:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))(l:C)
    {t:ℝ}{y:SpaceModel}(A:ActualS1NativeTerminalFinitePhysicalFace H l.val.point t y)
    (inside:∀ᶠ w in 𝓝 l.val.point,w∈A.nativeZeroGraph→w∈H.outside→w∈Subtype.val '' core)
    (ac:∀x y:H.outside,x∈core→y∈core→CausalIn H.g H.timeDirection H.outside x y→x=y)
    {k:C→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark C k)
    (ordinary:l.val.point∉H.HplusClosed∩H.HminusClosed):
    ∀u∈H.originalCenteredAffineDomain (k l).2,0<u→(H.originalCenteredAffinePhase (k l).2 u).1∉closure (Subtype.val '' core):=by
  exact H.the_true_original_terminal_defining_function_at_a_genuine_ordinary_finite_section_label_excludes_every_positive_attained_flight_of_its_intrinsically_marked_signed_maximal_ray core C l A.nativeZeroGraph A.rho A.rho_smooth A.rho_zero A.zero_germ A.tangent_positive inside ac marks ordinary

/-- Double finite edge of the same physical S₁, in a separately chosen genuine
corner room. The zero function is *not* reconstructed in the origin chart. -/
theorem the_actual_zero_sheet_returned_by_the_native_S1_terminal_itself_supplies_its_two_physical_corner_foot_readers_and_one_genuine_common_angular_homeomorphism
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}{t:ℝ}{y:SpaceModel}(A:ActualS1NativeTerminalFinitePhysicalFace H p t y)
    (D:H.OriginalOneSideCornerJetBox p)(future:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (side:Set M)(sr:∀ᶠ q in 𝓝 p,let a:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
      q∈side↔D.lowerSpatialContinuation a.2<a.1 ∧ a.1<D.upperSpatialContinuation a.2):
    let V:=OriginalCornerTransversePlane D.axis
    let e:=extChartAt STModel p;let _z:=e p
    let E:=A.nativeZeroGraph ∩ closure side ∩ (H.HplusClosed ∪ H.HminusClosed)
    ∃(G:D.ActualPhysicalFootChart true side)(P:D.ActualPhysicalFootChart false side)(B:Set V)(C:Set E),IsOpen B ∧ (0:V)∈B ∧ IsOpen C ∧
      (∃w:C,w.val.val=p) ∧ ∃i:B≃ₜC,
        (∀v:B,(i v).val.val∈H.HplusClosed→(G.read (i v).val.val).1=v.val) ∧
        (∀v:B,(i v).val.val∈H.HminusClosed→(P.read (i v).val.val).1=v.val) ∧
        (∀w:C,w.val.val∈H.HplusClosed→(i.symm w).val=(G.read w.val.val).1) ∧
        (∀w:C,w.val.val∈H.HminusClosed→(i.symm w).val=(P.read w.val.val).1):=by
  exact D.the_true_original_terminal_defining_function_at_a_genuine_double_label_produces_the_whole_local_angular_homeomorphism_on_both_physical_faces_and_its_two_actual_foot_readers future side sr A.nativeZeroGraph A.rho A.rho_smooth A.rho_zero A.zero_germ A.tangent_positive
end ActualS1NativeTerminalFinitePhysicalFace
end
end EMClassification
#print axioms EMClassification.ActualS1NativeTerminalFinitePhysicalFace.the_actual_finite_face_taken_directly_from_the_source_native_S1_terminal_itself_excludes_every_attained_nonzero_ordinary_marked_return_to_that_same_ambient_acausal_closure
#print axioms EMClassification.ActualS1NativeTerminalFinitePhysicalFace.the_actual_zero_sheet_returned_by_the_native_S1_terminal_itself_supplies_its_two_physical_corner_foot_readers_and_one_genuine_common_angular_homeomorphism
