import C30RTod5OneBareOriginalDegreeRosterSuppliesAllFourTrueStationaryClockPacketsAndBothPhysicalFieldsAtTheirLiteralOriginalZeroTimeEventsR4
import C30RTod5TheOneMatchedStationaryProductUsesEveryPrescribedDeepClockZeroEventWithoutChangingAnyPhysicalEndR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "P₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

variable {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- Local exact realization of the normalized mathematical clock zero
on the very same physical events chosen by every end model. -/
def C30RTod5ExactWrittenClockZeroEvents
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {I:Type*}{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    {old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I)}
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
    (J₀:∀i:I,ℝ→Y i→M) : Prop :=
    ∀i s,s>(U i).cut→∀y,∃ hp:J₀ i s y∈H.outside,
      (U i).chart.symm (s,y)=H.actualOrbitProjection ⟨J₀ i s y,hp⟩ ∧ (U i).time.t (J₀ i s y)=0

/-- Smooth matching on the original exterior, not separate choices of
a temporal function and terminal events. Both standard orbit and
standard two-sphere chart instances are fixed inside this interface. -/
def C30RTod5ActualClockMatchingTheSamePhysicalEndPair
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {I:Type*}{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    {old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I)}
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
    (J₀:∀i:I,ℝ→Y i→M) : Prop :=
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (C:ActualGraphNativeLogClockCollars Q (Option I))
      (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (k:OpenPartialHomeomorph Q SpaceModel)(B:ℝ)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ),
      0<B ∧ eAF.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere) ∧
      (C.room none:Set Q)=eAF.source ∧ C.depth none=(fun q=>(eAF q).1) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ eAF eAF.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ eAF.symm eAF.target ∧
      (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
      (∀i:I,(C.room (some i):Set Q)=(U i).chart.source ∧
        C.start (some i)=(U i).cut ∧ C.depth (some i)=fun q=>((U i).chart q).1) ∧
      ContMDiffOn STModel RModel ∞ T H.outside ∧
      (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
      N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
      N.twist=adm.twist ∧ (∀z,N.A.inverseChart z=adm.A.inverseChart z) ∧
      ∃a:Option I→ℝ, (∀j,C.start j≤a j) ∧
      (∀p,H.actualOrbitProjection p∈C.above none (a none)→T=ᶠ[𝓝 p.val]c30rTod5OriginalADMAffineClock adm) ∧
      (∀ i p,H.actualOrbitProjection p∈C.above (some i) (a (some i))→T=ᶠ[𝓝 p.val](U i).time.t) ∧
      ∀i s,s>a (some i)→∀y,T (J₀ i s y)=0
/-- Fixed data boundary: the all-end matcher keeps exactly the given
zero events. -/
theorem c30rTod5_a_fixed_family_of_physical_rim_writers_pays_its_same_exact_global_matched_clock
    {I:Type*}[Finite I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
    (r:ℝ)(r0:H.R<r)
    (outer:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (ot:outer.target=Ioi (Real.log r)×ˢ(univ:Set ActualEndUnitSphere))
    (os:(C.room none:Set (OrbitSpace H.flow H.outside))=outer.source)
    (rsource:outer.source=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖})
    (od:C.depth none=fun q=>(outer q).1)(start:Real.log r<C.start none)
    (rad:∀u:H.FarLabel,r<‖u.val‖→(outer (H.actualTailQuotient u)).1=Real.log ‖u.val‖)
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) C (some i))
    (J₀:∀i:I,ℝ→Y i→M)
    (zero:C30RTod5ExactWrittenClockZeroEvents adm U J₀):
    C30RTod5ActualClockMatchingTheSamePhysicalEndPair adm U J₀ :=by
  obtain ⟨x,xr⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  exact c30rTod5_matching_the_whole_time_to_its_fixed_actual_physical_end_packets_keeps_every_one_of_their_deep_written_events_exactly_at_global_time_zero adm C r r0 outer ot os rsource od start rad U J₀ zero x xr

theorem c30rTod5_the_bare_original_exterior_has_one_global_matched_temporal_product_with_the_true_fields_and_zero_time_events_of_all_four_unchanged_physical_rim_types
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    let Q:=OrbitSpace H.flow H.outside
    ∃ adm:RestActualOriginalPhysicalEndReceipt H τ,
      (∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (C₀:ActualGraphNativeLogClockCollars Q (Option I))
      (e:∀i:I,OpenPartialHomeomorph Q (ℝ×↥i.val)),
      (∀i,ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock R P i (D i) (e i) ∨
        ¬∃up:Bool,∀y∈i.val,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
    ∃ (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) C₀ (some i))
      (J₀:∀i:I,ℝ→↥i.val→M),
      (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm U J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPair adm U J₀ :=by
  classical
  intro Q
  obtain ⟨adm,lip,zero,R,P,D,C,e,models,r,outer,r0,ot,os,source,depth,start,rad,packets⟩:=
    c30rTod5_the_bare_exterior_supplies_all_four_true_rims_and_their_genuine_physical_fields_on_one_actual_counted_roster_and_literal_adm_end H core z₀ τ
  let I:=edgeComponents R.sectionSet
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI:Finite I:=parts.1.to_subtype
  letI cp(i:I):CompactSpace ↥i.val:=by
    obtain ⟨l,cl⟩:=i.property
    exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  choose W J₀ fields zeros using packets
  have exactEvent:C30RTod5ExactWrittenClockZeroEvents adm W J₀:=zeros
  have result:C30RTod5ActualClockMatchingTheSamePhysicalEndPair adm W J₀:=
    c30rTod5_a_fixed_family_of_physical_rim_writers_pays_its_same_exact_global_matched_clock
      adm C r r0 outer ot os source depth start rad W J₀ exactEvent
  exact ⟨adm,lip,zero,R,P,D,C,e,models,W,J₀,fields,exactEvent,result⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_fixed_family_of_physical_rim_writers_pays_its_same_exact_global_matched_clock
#print axioms EMClassification.Tod4.c30rTod5_the_bare_original_exterior_has_one_global_matched_temporal_product_with_the_true_fields_and_zero_time_events_of_all_four_unchanged_physical_rim_types
