import C30RSeatEndsAllFourUnchangedPhysicalClockZeroWritersCarryTheSameSmoothCanonicalThreePotentialTraceOnTheirOwnGenuineChosenAngularAtlasR3
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open Tod3.Recovery Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "PC" => 𝓘(ℝ,Ω)
local notation "VC" => 𝓘(ℝ,V₃)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def actualOriginalCanonicalPotentialTracesOfTheseSameClockZeroEvents
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {I:Type*}{Y:I→Type*}[∀i,TopologicalSpace (Y i)]{old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I)}
 (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))(J₀:∀i:I,ℝ→Y i→M)
 (tr:∀i:I,Y i→V₃):Prop:=
 ∀i,letI:ChartedSpace Ω (Y i):=(U i).charted; ContMDiff PC VC ∞ (tr i) ∧ ∀y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr i y))

/-- The very original alpha-type on every end, including an uncreated mixed
vertex, owns its uniquely determined scalar used on each cofinal cap.
No case supplies a fitted scalar, a separate angle atlas, a bounded
affine time, or another zero section. -/
theorem the_genuine_clock_zero_on_the_four_original_registered_end_types_owns_its_unique_smooth_original_canonical_scalar_triple_on_the_same_entire_angular_roster
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
 (old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option (edgeComponents R.sectionSet)))
 (e:∀i:edgeComponents R.sectionSet,OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥i.val))
 (U:∀i:edgeComponents R.sectionSet,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
 (J₀:∀i:edgeComponents R.sectionSet,ℝ→↥i.val→M)
 (fields:∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Q R F i (D i) (e i) (U i).charted (U i).time.t (J₀ i))
 (zeros:C30RTod5ExactWrittenClockZeroEvents adm U J₀)(matched:C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀):
 ∃! tr:∀i:edgeComponents R.sectionSet,↥i.val→V₃,actualOriginalCanonicalPotentialTracesOfTheseSameClockZeroEvents adm U J₀ tr:=by
 classical
 let I:=edgeComponents R.sectionSet
 letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
 letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
 have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
 letI:Finite I:=parts.1.to_subtype
 letI cp(i:I):CompactSpace ↥i.val:=by obtain ⟨l,cl⟩:=i.property;exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
 have cycles:=every_original_inner_end_of_the_same_global_retained_physical_clock_has_all_of_its_own_angular_mod_two_cycles_filled_without_rechoosing_the_marked_section adm U J₀ matched
 obtain ⟨C,eAF,k,r,N,T,rp,tar,oroom,odepth,os,oi,oread,native,inner,tS,future,tRead,
    sameA,sameM,sameE,sameB,sameT,sameInv,a,late,afgerm,itgerm,tzero⟩:=matched
 have cutoff(i:I):(U i).cut≤a (some i):=by rw [←(inner i).2.1];exact late (some i)
 have zz(i:I)(s:ℝ)(h:a (some i)<s)(y:↥i.val):
      (N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y:=by
    obtain ⟨Y,ye,Y0⟩:=zeros i s ((cutoff i).trans_lt h) y
    let p:H.actualOutsideOpen:=⟨J₀ i s y,Y⟩
    have r':N.product.symm p=(0,(U i).chart.symm (s,y)):=(tRead p).trans (Prod.ext (tzero i s h y) ye.symm)
    have eq:N.product (0,(U i).chart.symm (s,y))=p:=(congrArg N.product r'.symm).trans (N.product.apply_symm_apply p)
    exact congrArg (fun v:↥H.actualOutsideOpen=>v.val) eq
 have each(i:I):
    letI:ChartedSpace Ω ↥i.val:=(U i).charted
    ∃ tr:↥i.val→V₃,ContMDiff PC VC ∞ tr ∧ ∀y,Tendsto (fun s:ℝ=>let p:=J₀ i s y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)):=by
   obtain ⟨x,hx⟩:=i.property
   let base:↥i.val:=⟨x,(show connectedComponent x=i.val from hx) ▸ mem_connectedComponent⟩
   exact each_of_the_four_actual_clock_zero_readers_of_one_canonical_roster_carries_its_own_smooth_original_potential_triple_without_an_external_horizon_value
     adm N Q R F i (D i) (e i) (U i) (J₀ i) (a (some i)) (cutoff i) (zz i) (cycles i base) (fields i)
 choose t proof using each
 refine ⟨t,proof,?_⟩
 intro f hf
 funext i y
 exact tendsto_nhds_unique ((hf i).2 y) ((proof i).2 y)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_clock_zero_on_the_four_original_registered_end_types_owns_its_unique_smooth_original_canonical_scalar_triple_on_the_same_entire_angular_roster
