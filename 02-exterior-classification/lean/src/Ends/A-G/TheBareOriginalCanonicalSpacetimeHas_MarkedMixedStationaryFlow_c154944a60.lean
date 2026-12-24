import C30RSeatEndsOneTrueCountedCofinalPhysicalRimFamilyKeepsItsLiteralPacketAngularAtlasAndTheAllTimeMovingMixedLabelOnExactlyItsChosenOriginalWriters
import C30RSeatEndsTheSameOriginalDegreeOneCofinalMaterialEndBookChoosesEveryGenuineClockAndCapTogetherWithItsOwnCanonicalSharpFamilyInAllFourCasesR3
import C30RSeatEndsTheSameBareCanonicalPhysicalFillingCarriesTheTrueUniformAllOrderSharpFamilyAtEveryActualExtremeRimOnTheOriginalGlobalClockAndItsActualZeroSectionR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω₀" => (ℝ×ℝ)
theorem the_bare_original_exterior_keeps_the_same_clock_zero_material_rims_with_their_actual_ordinary_angular_atlas_and_full_marked_mixed_transport_in_its_single_canonical_stationary_Ernst_family
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃ Q₀:ActualNormalizedErnstPotentials H,∃ adm:RestActualOriginalPhysicalEndReceipt H τ,
      adm.orientation=Q₀.o ∧ adm.electric=Q₀.a ∧ adm.magnetic=Q₀.b ∧ adm.twist=Q₀.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    let ZΘ(i:I):=↥i.val
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
      (e:∀i:I,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ZΘ i))
      (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=ZΘ i) old (some i))
      (J₀:∀i:I,ℝ→ZΘ i→M),
      (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      (∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Q₀ R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm U J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀ ∧
      ∃ (p₀:Bool×OrbitSpace H.flow H.outside)(j₀:(Σ j:Option I,C30RTod5SharpRimAngle ZΘ j)),
        C30RTod5TheSameClockOwnsItsExactCofinalPhysicalFillingFamily adm U J₀ Q₀ p₀ j₀  :=by
  classical
  obtain ⟨Q₀,adm,oe,ae,be,te,lip,d0⟩:=the_bare_original_input_produces_one_canonical_Ernst_and_one_actual_ADM_receipt_writing_the_same_three_original_fields_and_clock H τ
  let Q:=OrbitSpace H.flow H.outside
  obtain ⟨R,P,D,old,e,models,r,outer,r0,ot,os,source,depth,start,rad,packets⟩:=
    the_single_original_counted_roster_retains_the_actual_atlas_of_its_ordinary_material_clock_and_the_true_all_time_motion_of_its_mixed_physical_rims H core z₀ adm Q₀ ae be te
  let I:=edgeComponents R.sectionSet
  let ZΘ(i:I):=↥i.val
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI:Finite I:=parts.1.to_subtype
  letI cp(i:I):CompactSpace (ZΘ i):=by
    obtain ⟨l,cl⟩:=i.property
    exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  choose W write physical sharpen recipes literal using packets
  have zero:C30RTod5ExactWrittenClockZeroEvents adm W write:=literal
  have matched:=c30rTod5_a_fixed_family_of_physical_rim_writers_pays_its_same_exact_global_matched_clock_and_retains_the_true_cartesian_outer_domain
    adm old r r0 outer ot os source depth start rad W write zero
  let y₀:ActualEndUnitSphere:=⟨‖z₀.val‖⁻¹ • z₀.val,by
    have n:0<‖z₀.val‖:=(H.selectedEnd.R₀_pos.trans H.beyond_original_radius).trans z₀.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']⟩
  let p₀:Bool×Q:=(false,H.actualTailQuotient z₀)
  let j₀:(Σ j:Option I,C30RTod5SharpRimAngle ZΘ j):=⟨none,ULift.up y₀⟩
  have fill:=every_original_inner_end_of_the_same_global_retained_physical_clock_has_all_of_its_own_angular_mod_two_cycles_filled_without_rechoosing_the_marked_section adm W write matched
  refine ⟨Q₀,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,W,write,physical,?_,zero,matched,p₀,j₀,?_⟩
  · intro i
    obtain ⟨x,hx⟩:=i.property
    let base:↥i.val:=⟨x,(show connectedComponent x=i.val from hx) ▸ mem_connectedComponent⟩
    exact sharpen i (fill i base)
  · exact ⟨inferInstance,c30rTod5_the_original_matched_temporal_product_and_its_same_physical_cap_sources_supply_every_true_cofinal_model_filling
      adm W write zero matched recipes Q₀ p₀ j₀⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_bare_original_exterior_keeps_the_same_clock_zero_material_rims_with_their_actual_ordinary_angular_atlas_and_full_marked_mixed_transport_in_its_single_canonical_stationary_Ernst_family
