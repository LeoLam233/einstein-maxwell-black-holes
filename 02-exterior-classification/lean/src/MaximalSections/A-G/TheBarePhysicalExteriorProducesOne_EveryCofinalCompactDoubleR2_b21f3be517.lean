import C30RTod5TheSameActualADMBasisAndBareOriginalCutProduceOnePhysicalEndRosterAndEveryExactNativeCapPhaseR2
import C30RTod5TheActualMatchedOriginalClockAndItsOwnEndPhasesPayOneWholeTrueCofinalPhysicalFillingFamilyR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Ω" => (ℝ×ℝ)

/-- The resulting true filled family, kept at the same orbit labels and
the same literal four physical zero-events. All source charts and
normalization parameters occur before the dependent filling type. -/
def C30RTod5TheSameClockOwnsItsExactCofinalPhysicalFillingFamily
    {I:Type*} {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {old:ActualGraphNativeLogClockCollars Q (Option I)}
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
    (J₀:∀i:I,ℝ→Y i→M)(Q₀:ActualNormalizedErnstPotentials H)(p₀:Bool×Q)(j₀:(Σ j:Option I,C30RTod5SharpRimAngle Y j)):Prop :=
    ∃ fin:Finite I,
    letI:Finite I:=fin
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (C:ActualGraphNativeLogClockCollars Q (Option I))(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
      (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
      (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Option I→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel),
      ContMDiffOn STModel RModel ∞ T H.outside ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF r ∧
      (B.log none).source=eAF.source ∧
      (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
      (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      (∀ (i:I) (s:ℝ),s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
      C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
      letI : ∀ i:Option I,ChartedSpace (C30RTod5SharpRimVectorModel (I:=I) i) (C30RTod5SharpRimAngle Y i):=B.ch
      letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      ∃ (A:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (A i))
        (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=C30RTod5SharpRimVectorModel (I:=I)) (C30RTod5SharpRimAngle Y))
        (kind:Option I→C30RTod5OriginalCapType)(κ:Option I→ℝ),
        (∀ i:I,∀s y,G.Γ (some i) s y=(A i).Γ y∧G.γ (some i) s y=(A i).γ y ∧
          G.Yfield (some i) s y=(A i).Y y∧G.Wfield (some i) s y=(A i).W y) ∧
        (kind none=.asymptoticallyFlat) ∧
        C30RTod5NativeCofinalPhysicalCapsAreInstalled C B a L N Q₀ G kind κ p₀ j₀

/-- From the actual exterior, the cofinal cut and a single literal ADM
receipt, all three cap metrics are installed on the actual signed
doubles, laid out in the same stationary clock as the four physical
terminal packets. The original region is unchanged at level one. -/
theorem c30rTod5_the_actual_marked_original_exterior_builds_one_matched_clock_and_all_its_real_cofinal_caps_over_its_own_native_angular_roster
    (core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)
    (adm:RestActualOriginalPhysicalEndReceipt H τ)(Q₀:ActualNormalizedErnstPotentials H) :
    ∃ R:OriginalC30RSignedDegreeSection H,
    let I:=edgeComponents R.sectionSet
    let Y(i:I):=↥i.val
    ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
      (old:ActualGraphNativeLogClockCollars Q (Option I))
      (e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
      (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
      (J₀:∀i:I,ℝ→Y i→M),
      (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
      C30RTod5ExactWrittenClockZeroEvents adm U J₀ ∧
      C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀ ∧
      ∃ (p₀:Bool×Q)(j₀:(Σ j:Option I,C30RTod5SharpRimAngle Y j)),
        C30RTod5TheSameClockOwnsItsExactCofinalPhysicalFillingFamily adm U J₀ Q₀ p₀ j₀ :=by
  classical
  obtain ⟨R,P,D,old,e,models,r,outer,r0,ot,os,source,depth,start,rad,packets⟩:=
    c30rTod5_a_fixed_true_original_ADM_receipt_and_the_marked_exterior_produce_one_four_kind_rim_roster_with_all_same_native_cap_recipes H core z₀ adm
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI:Finite I:=parts.1.to_subtype
  letI cp(i:I):CompactSpace (Y i):=by
    obtain ⟨l,cl⟩:=i.property
    exact isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
  choose W write physical recipes literal using packets
  have zero:C30RTod5ExactWrittenClockZeroEvents adm W write:=literal
  have matched:=c30rTod5_a_fixed_family_of_physical_rim_writers_pays_its_same_exact_global_matched_clock_and_retains_the_true_cartesian_outer_domain
    adm old r r0 outer ot os source depth start rad W write zero
  let y₀:ActualEndUnitSphere:=⟨‖z₀.val‖⁻¹ • z₀.val,by
    have n:0<‖z₀.val‖:=(H.selectedEnd.R₀_pos.trans H.beyond_original_radius).trans z₀.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']⟩
  let p₀:Bool×Q:=(false,H.actualTailQuotient z₀)
  let j₀:(Σ j:Option I,C30RTod5SharpRimAngle Y j):=⟨none,ULift.up y₀⟩
  refine ⟨R,P,D,old,e,W,write,physical,zero,matched,p₀,j₀,?_⟩
  exact ⟨inferInstance,c30rTod5_the_original_matched_temporal_product_and_its_same_physical_cap_sources_supply_every_true_cofinal_model_filling
    adm W write zero matched recipes Q₀ p₀ j₀⟩

theorem c30rTod5_the_bare_original_spacetime_has_all_three_actual_physical_models_on_one_cofinal_family_of_same_clock_compact_doubles
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃ adm:RestActualOriginalPhysicalEndReceipt H τ,
      (∃k:ℝ≥0,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
    ∃ Q₀:ActualNormalizedErnstPotentials H,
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
  obtain ⟨adm,lip,zero⟩:=actual_original_input_produces_one_ADM_twist_product_receipt_with_solved_small_shear H τ
  obtain ⟨Q₀⟩:=actual_normalized_Ernst_potentials_from_original_input H
  exact ⟨adm,lip,zero,Q₀,c30rTod5_the_actual_marked_original_exterior_builds_one_matched_clock_and_all_its_real_cofinal_caps_over_its_own_native_angular_roster core z₀ adm Q₀⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_bare_original_spacetime_has_all_three_actual_physical_models_on_one_cofinal_family_of_same_clock_compact_doubles
