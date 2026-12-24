import C30RTod5TheSameActualFourKindsPayBothOriginalInnerScalarPricesThroughTheirFixedMatchedStationaryProductR4
import C30RTod5TheActualUnitHarmonicEndSuppliesBothNativeOuterScalarLimitsOnEveryOriginalLogarithmicSphereR2
import C30RTod5TheActualSameCofinalRimAtlasPaysPhysicalScalarsAndSignedDoubleDomainsForItsWholePositiveBandR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "OrbitQ" => C30RBase H
local instance : ChartedSpace SpaceModel OrbitQ := H.actualOrbitChartedSpace

variable (R:OriginalC30RSignedDegreeSection H)
local notation "Ix" => edgeComponents R.sectionSet
local notation "Labels" => (fun i:Ix=>Subtype i.val)
local notation "Idx" => Option Ix
local notation "Ang" => C30RTod5SharpRimAngle Labels
local notation "Ω" => (ℝ×ℝ)

set_option maxHeartbeats 0 in
/-- Along the actual global logarithmic collars of a single chosen
roster, the original Killing square and the actual inverse clock
supply all annular signs for each fixed positive continuation band.
Only the numbers defining later levels are changed. -/
theorem c30rTod5_the_same_actual_matched_roster_supplies_the_complete_late_filling_domains_and_positive_parameter_annular_prices
    [Finite Ix](adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (D:∀i:Ix,PhysicalReferenceForOneOriginalMark R i)(old C:ActualGraphNativeLogClockCollars OrbitQ Idx)
    (e:∀i:Ix,OpenPartialHomeomorph OrbitQ (ℝ×Labels i))
    (U:∀i:Ix,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Labels i) old (some i))
    (J₀:∀i:Ix,ℝ→Labels i→M)
    (T:M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (tRead:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (k:OpenPartialHomeomorph OrbitQ SpaceModel)(eAF:OpenPartialHomeomorph OrbitQ (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (rad:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (B:C30RTod5ActualSharpFillingRimAtlas (Q:=OrbitQ) Labels)
    (a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(z:Ang none)
    (src:(B.log none).source=eAF.source)
    (written:∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2))
    (same:∀i,B.log (some i)=(U i).chart)
    (rooms:∀i,(C.room i:Set OrbitQ)=(B.log i).source)
    (depth:∀i,C.depth i=fun q=>(B.log i q).1)
    (late:∀i,(U i).cut≤a (some i))
    (event:∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y)
    (germ:∀i (p:H.actualOutsideOpen),H.actualOrbitProjection p∈(B.log (some i)).source→
      a (some i)<(B.log (some i) (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val](U i).time.t)
    (strong:∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
      adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i))
    (pc:∀i,Continuous (fun z:ℝ×Labels i=>(D i).P.eval z.1 z.2))
    (δ:ℝ)(dp:0<δ):
    ∃ (m:Idx→ℝ),(∀i,a i≤m i) ∧ C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B m L ∧
      C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ :=by
  classical
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  have cmp(i:Ix):CompactSpace ↥i.val:=by
    obtain ⟨x,hx⟩:=i.property
    have eq : connectedComponent x=i.val := hx
    have h : IsCompact i.val := by rw [←eq]; exact (parts.2.1 x).2.1
    exact isCompact_iff_compactSpace.mp h
  letI (i:Ix) : CompactSpace (Labels i):=cmp i
  have inner(i:Ix):∃C≥0,∀u:ℝ,∃l:ℝ,∀s≥l,∀y:Labels i,
      let q:=(B.log (some i)).symm (s,y);
      -C≤c30rOriginalF H (N.product (0,q)).val ∧ c30rTod5OriginalTrueOrbitInverseClock N q≤ -u:=by
    have gi(s:ℝ)(S:s>a (some i))(y:Labels i):
        let p:=N.product (0,(U i).chart.symm (s,y))
        T=ᶠ[𝓝 p.val](U i).time.t:=by
      dsimp only
      let q:=(U i).chart.symm (s,y)
      let p:=N.product (0,q)
      have sq:(s,y)∈(U i).chart.target:=by
        rw [(U i).target]
        exact ⟨((U i).deep.le.trans (late i)).trans_lt S,mem_univ _⟩
      have o:H.actualOrbitProjection p=q:=N.orbit 0 q
      have m:q∈(U i).chart.source:=(U i).chart.map_target sq
      have d:(U i).chart q=(s,y):=(U i).chart.right_inv sq
      apply germ i p
      · rw [o,same i];exact m
      · rw [o,same i,d];exact S
    rw [same i]
    letI : CompactSpace ↥i.val:=cmp i
    exact c30rTod5_each_same_original_four_kind_end_book_pays_its_unmodified_Killing_lower_bound_and_inverse_pole_with_one_late_depth
      adm N Qe R P i (D i) old (some i) (e i) (U i) (J₀ i) (a (some i)) (late i) T Ts tRead
      (event i) gi (strong i) (pc i)
  have outer:=c30rTod5_the_same_true_unit_harmonic_end_supplies_both_original_outer_scalar_prices_on_each_whole_logarithmic_sphere
    N Qe unit k eAF r rp AF rad T Ts tRead
  have target: eAF.target=Ioi (Real.log r)×ˢ(univ:Set ActualEndUnitSphere):=
    (the_already_selected_harmonic_ADM_log_chart_has_exactly_its_full_logarithmic_sphere_and_its_own_literal_physical_zero_time_inverse
      N k eAF r rp AF rad).1
  exact c30rTod5_the_actual_outer_and_inner_scalar_prices_choose_one_late_physical_filling_roster_for_the_whole_positive_band
    N C B a L z rooms depth eAF (Real.log r) target src written inner outer δ dp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_matched_roster_supplies_the_complete_late_filling_domains_and_positive_parameter_annular_prices
