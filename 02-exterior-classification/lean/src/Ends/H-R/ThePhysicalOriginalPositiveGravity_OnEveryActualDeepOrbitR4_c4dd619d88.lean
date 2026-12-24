import C30RSeatEndsTheBareOriginalMarkedExteriorAndItsOneLiteralADMHarmonicErnstGaugeHaveTheCompleteSharpMetricFamilyOnEveryActualTerminalOfOneMatchedClockAndAllCofinalFillingsR3
import C30RSeatEndsEveryDeepPointOfTheOriginalPositiveGravityCountedTimeZeroMapAndItsEntireActualOrbitCarryTheUniformInverseClockPriceOfTheSameCanonicalFamily
import C30RSeatEndsTheTwoMixedAndTheOrdinaryPositiveHorizonsOfTheOriginalCountedCanonicalErnstRosterPayTheUniformActualTimeInverseOnEveryTrueOrbitOfTheirOwnDeepRimR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω₀" => (ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
def OriginalExtremeMemberWithCanonicalTerminalFamilyOnThisCountedClock
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (time:M→ℝ)(write:ℝ→↥c.val→M):Prop:=
 (∃(up:Bool)(T:ℝ)(ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(v:ℝ×↥c.val)→TVec (V v)),
 ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0 ∧
 OriginalActualTerminalZeroCutRetainsItsSameNormalizedChargedFieldsAndItsWholeSharpMetricFamilyOnThatIdenticalExtremeEnd Qe R c D up ch
  (fun r v=>(if up then H else H.horizonTimeReverse).actualExpBase (V v,r • N v)) time write)


theorem each_real_nonextreme_member_of_the_original_canonical_Ernst_terminal_book_has_its_whole_true_saturated_inverse_clock_bound_on_that_unchanged_material_cut
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val](D:PhysicalReferenceForOneOriginalMark R c)
 {I:Type*}(old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I)(idx:I)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (W:C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=↥c.val) old idx)(write:ℝ→↥c.val→M)
 (zero:∀s>W.cut,∀y,∃h:write s y∈H.outside,W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,h⟩ ∧ W.time.t (write s y)=0)
 (fields:OriginalCompleteFourKindCanonicalSharpTerminalFamiliesInTheVerySameCountedWritersAndTheirActualClockZeroEvents adm Qe R P c D e W.time.t write):
 OriginalExtremeMemberWithCanonicalTerminalFamilyOnThisCountedClock Qe R P c D W.time.t write ∨
 OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe W.time.t write:=by
 rcases fields with plain|⟨_,k,U,b,B,_,_,_,_,mixed⟩
 · obtain ⟨up,sg,T,Tp,pt,ch,κ,u,V,N,model,base,branch⟩:=plain
   let J:=fun (r:ℝ)(v:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V v,r • N v)
   rcases branch with ⟨eq,extreme⟩|⟨kp,phys,ext⟩
   · subst κ;exact Or.inl ⟨up,T,ch,u,V,N,model,extreme⟩
   · right
     letI:ChartedSpace Ω ↥c.val:=ch
     letI:IsManifold PC ∞ ↥c.val:=model.2.1
     obtain ⟨A,B,tube⟩:=the_positive_ordinary_physical_end_with_its_actual_Fermi_source_and_original_zero_events_has_the_strict_canonical_time_inverse_at_every_real_time adm Qe old idx R c W write zero e up κ T ch model.2.1 J phys ext
     apply every_deep_registered_clock_zero_point_reads_the_same_uniform_inverse_square_on_its_whole_true_orbit_from_the_original_finite_physical_rim Qe (chartAt Ω) (actualArmSpacetimeRead J κ) (fun i=>((B i).O:Set E)) W.time.t _ _ _ write id _ tube
     intro r rp y
     simpa only [id_eq,neg_neg,Real.exp_log rp] using (phys.2.2.2.2 (-Real.log r) y).symm
 · right
   have consume {K:Type uM}[TopologicalSpace K](mark:↥c.val→K)
     (same:OriginalMixedTerminalHasOneCanonicalSharpAllParameterMetricFamilyOnItsVerySamePhysicalFieldCoverClockAndTimeZeroCut H adm Qe D.P mark W.time.t write):
     OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe W.time.t write:=by
     letI:CompactSpace K:=by
       constructor
       have h:=isCompact_univ.image same.1
       rwa [Set.image_univ,same.2.2.1.range_eq] at h
     obtain ⟨κ,Gmap,A,B,kp,cut,tube⟩:=both_genuine_counted_mixed_terminal_types_supply_the_uniform_canonical_clock_inverse_on_every_time_translate_of_their_own_true_diagonals adm Qe old idx W write zero D.P mark same
     apply every_deep_registered_clock_zero_point_reads_the_same_uniform_inverse_square_on_its_whole_true_orbit_from_the_original_finite_physical_rim Qe (fun i=>(A i).θ) (fun i=>(A i).X) (fun i=>((B i).O:Set E)) W.time.t _ 1 1 write mark _ tube
     intro r rp y
     simpa only [neg_neg,Real.exp_log rp] using (cut (-Real.log r) y).symm
   rcases mixed with ⟨all,emb,kept,native⟩|⟨_,_,native⟩
   · exact consume _ native
   · exact consume _ native
theorem the_bare_original_Ernst_family_reads_the_uniform_negative_inverse_of_its_own_chosen_time_at_every_real_stationary_translate_of_every_original_nondegenerate_material_end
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
      (∀i,OriginalCompleteFourKindCanonicalSharpTerminalFamiliesInTheVerySameCountedWritersAndTheirActualClockZeroEvents adm Q₀ R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      (∀i,OriginalExtremeMemberWithCanonicalTerminalFamilyOnThisCountedClock Q₀ R P i (D i) (U i).time.t (J₀ i) ∨ OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Q₀ (U i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm U J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀ ∧
      ∃ (p₀:Bool×OrbitSpace H.flow H.outside)(j₀:(Σ j:Option I,C30RTod5SharpRimAngle ZΘ j)),
        C30RTod5TheSameClockOwnsItsExactCofinalPhysicalFillingFamily adm U J₀ Q₀ p₀ j₀  :=by
  classical
  obtain ⟨Qe,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,U,J,raw,sharp,zero,matched,p₀,j₀,caps⟩:=the_bare_original_exterior_owns_the_actual_canonical_Ernst_deformation_of_all_its_four_physical_terminal_rims_in_the_same_global_temporal_clock_and_the_same_cofinal_cap_fillings H core z₀ τ
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  refine ⟨Qe,adm,oe,ae,be,te,lip,d0,R,P,D,old,e,U,J,raw,sharp,?_,zero,matched,p₀,j₀,caps⟩
  intro i
  letI:CompactSpace ↥i.val:=by
    obtain ⟨l,cl⟩:=i.property
    exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  exact each_real_nonextreme_member_of_the_original_canonical_Ernst_terminal_book_has_its_whole_true_saturated_inverse_clock_bound_on_that_unchanged_material_cut adm Qe R P i (D i) old (some i) (e i) (U i) (J i) (zero i) (sharp i)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_real_nonextreme_member_of_the_original_canonical_Ernst_terminal_book_has_its_whole_true_saturated_inverse_clock_bound_on_that_unchanged_material_cut
#print axioms EMClassification.C30RSeatEnds.the_bare_original_Ernst_family_reads_the_uniform_negative_inverse_of_its_own_chosen_time_at_every_real_stationary_translate_of_every_original_nondegenerate_material_end
