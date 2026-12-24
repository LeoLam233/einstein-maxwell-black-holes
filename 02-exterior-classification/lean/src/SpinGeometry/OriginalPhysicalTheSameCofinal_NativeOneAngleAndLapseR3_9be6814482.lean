import C30RTod5TheSameAlreadySelectedPhysicalDoubleSuppliesItsOwnTwoSmoothNativeChartDirectionsAndFiniteContinuationMeasure
import C30RSeatSpin.OriginalPhysicalTheSameActuallyInstalledCanonicalDoubleReflectsItsOwnWholeSolvedFamilyAndItsTrueRimAnglesR3
import C30RSeatSpin.OriginalPhysicalTheSameMarkedComparisonCutItsLiteralMirrorAndTheirCommonTemporalBandHaveExactlyTheOriginalPairedRimsR6
import C30RSeatSpin.OriginalPhysicalEveryPointBetweenTheTwoOriginalComparisonCoresLiesInTheSameOpenDeepPhysicalEndBand
import C30RTod5TheEntireActualWalkingBandHasItsOriginalTemporalClockOnEveryRetainedAndInstalledPointR4
import C30RSeatSpin.OriginalPhysicalTheSameMarkedCompactFillingContinuesFromItsTrueNativeRimLapseAndOneAbsoluteAngleR8

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {M S I T E:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Finite I][Fintype (Option I)]{Y:I→Type*}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
  [NormedAddCommGroup E][NormedSpace ℝ E]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H
local instance c30rTod2SameOriginalPhaseFillAngleOrbitChart : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
local notation "Idx" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)

set_option maxHeartbeats 0 in
/-- With its original two-way paths, its genuine old seed, and the measured
positive comparison rims, the actual cofinal double continues its own
sharp family. The reflection, original time on the joining band, both
native chart directions, finite physical volume and native future sign
are properties of that very filling; none is a further measured end
hypothesis. -/
theorem c30rTod2_the_same_installed_original_double_uses_its_actual_old_seed_and_its_retained_native_page_to_continue_from_one_true_angle_per_original_mark
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    {K:Set Q}(d:K→ℝ)
    (xc:CompactSpace (ActualFillingDouble d))(xt:T2Space (ActualFillingDouble d))
    (xs:SecondCountableTopology (ActualFillingDouble d))(xn:ConnectedSpace (ActualFillingDouble d))
    (A:ActualFillingOriginalInteriorAndTerminalCharts d Q T E)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)(R:C30RTod5ActualSameTruncationShellRoster A L Idx)
    (δ η:ℝ)(dp:0<δ)(dl:δ<1)(η0:0≤η)(ηsmall:2*η+η^2<δ*(1+δ)^3/4)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ)))
    (Pcap:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ)))
    (model:∀j,W.model j=Pcap.producesIntrinsicCaps.writtenModel j)
    (old:Bool×Q)(terminal:T)(m c:Idx→ℝ)(deeper:∀i,m i<c i)
    (price:C30RTod5ActualCofinalPhysicalAnnularPriceOnOneFixedParameterBand N B m δ)
    {φ:Idx→ℝ→ℝ}(cut:C30RTod5SamePhysicalCutRadius B.log c φ)
    (high:∀i,IsClosed {q:Q|q∈(B.log i).source∧c i≤(B.log i q).1})
    (sep:Pairwise (Disjoint on (fun i=>(B.log i).source)))
    (P:OpenPartialHomeomorph Q (ActualFillingDouble d))
    (keep:c30rTod5SameOriginalCut B.log c⊆P.source)(ret:P.source⊆K)
    (read:∀q (oq:q∈P.source),P q=actualFillingDoubleIncl d true ⟨q,ret oq⟩)
    (positive:∀q (oq:q∈P.source),0<d ⟨q,ret oq⟩)
    (raw:∀x∈H.outside,c30rOriginalF H x<1)(x₀:ActualFillingDouble d):
    let X:=ActualFillingDouble d
    let C:=A.closedWrittenDoubleCover.repackNative L
    letI:ChartedSpace SpaceModel X:=C.sameChartedSpace d
    letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold d
    letI:CompactSpace X:=xc
    letI:T2Space X:=xt
    letI:SecondCountableTopology X:=xs
    letI:ConnectedSpace X:=xn
    letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    letI:MeasurableSpace X:=borel X
    letI:BorelSpace X:=⟨rfl⟩
    letI:Nonempty X:=⟨x₀⟩
    let K₀:=c30rTod5SameOriginalCut B.log c
    let KP:=P '' K₀
    let Mark:=⋃i,(fun y:Ang i=>P ((B.log i).symm (c i,y))) '' {y|(c i,y)∈(B.log i).target}
    let Lb:=fun r x=>c30rTod2OriginalStationaryComparisonL N Qe r (P.symm x)
    ∀(A':ActualSpatialMetricAtlas X)(F:C30RTod5ActualSameFillingSharpFamily A')
      (j:X→C30RTod5SignedFillIndex H T)
      (U:∀s:Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A' F s.val),
    (∀x,A'.chart x=C.chart (j x))→
    (∀s∈Icc δ (1:ℝ),∀x y,F.G s x y=(W.actualWholePhysicalFill old terminal).actualTensor s (j x) y)→
    (∀p a b,ContDiffOn ℝ ∞ (fun z:ℝ×SpaceModel=>F.G z.1 p z.2 a b) (Icc δ (1:ℝ)×ˢ(A'.chart p).target))→
    (∀p y,y∈(A'.chart p).target→Continuous (fun s:Icc δ (1:ℝ)=>(U s).v p y))→
    (∀s∈Icc δ (1:ℝ),∀p y,y∈(A'.chart p).target→∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (J a) (J b))→
    (∃p:X,∀s:Icc δ (1:ℝ),let y:=A'.chart p p;let G:=F.G s.val p y
        (U s).v p y=c30rTod5ActualUnitTimeSpatialColumn G ∧ (G⁻¹) 0 0<0 ∧ G 0 0<0)→
    ∀(u₁:X→ᵇℝ),C30RTod5ActualNormalizedSharpZero F x₀ 1 u₁→
    ∀T₀:ℝ,
    (∀s:Icc δ (1:ℝ),∀x:X,
      C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (-T₀,x₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A' F s.val (U s) (0,x) (T₀,x₀))→
    (∀p∈P.source,∀q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A'.chart (P p)).source ∧ A'.chart (P p) (P q)=(extChartAt CutModel p) q ∧
      ∀r∈Icc δ (1:ℝ),∀a:ℝ,(F.nativeSharp r).metricAt 0 (P p)
        (actualAxisRepack.symm (a,(extChartAt CutModel p) q))=
          c30rGSharpFromOriginal N Qe p r (actualAxisRepack.symm (a,(extChartAt CutModel p) q)))→
    (∀r∈Icc δ (1:ℝ),∀u:X→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ r u→
      ∀i (y:Ang i),(c i,y)∈(B.log i).target→
      let x:=P ((B.log i).symm (c i,y))
      let Pc:=actualFillingCenteredNativePressure A' (F.nativeSharp r) 0 x (u∘(A'.chart x).symm)
      let Nb:=(Lb r x)^((1:ℝ)/3)/Real.sqrt Pc
      |Nb-(1+r)/2|≤η ∨ |Nb|≤η)→
    (∀he:∀p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target,
      ∀ i,∃ m≥1,∀ r∈Icc δ (1:ℝ),∀ u:X→ᵇℝ,
      ∀ (U₀:C30RTod5ActualNormalizedSharpZero F x₀ r u),
      ∀ y:Ang i,(c i,y)∈(B.log i).target→
      let x:=P ((B.log i).symm (c i,y))
      let uc (p:X) : ContDiffOn ℝ 2 (u∘(A'.chart p).symm) (A'.chart p).target :=
        (contMDiffOn_iff_contDiffOn.mp (U₀.1.comp_contMDiffOn (he p))).of_le
          (show (2:ℕ∞ω)≤∞ by simp)
      |((F.nativeSharp r).registerSameHeight 0 u uc U₀.2.2.1).writtenFixedComparisonAngle
        (fun _=>0) x (A'.chart x x)|≤m)→
    ∀r∈Icc δ (1:ℝ),∃u,C30RTod5ActualNormalizedSharpZero F x₀ r u ∧
      ∀x∈KP,0<c30rTod5NativeSharpContactGap F Lb r u x:=by
  intro X C
  letI:ChartedSpace SpaceModel X:=C.sameChartedSpace d
  letI:IsManifold CutModel ∞ X:=C.sameDoubleIsManifold d
  letI:CompactSpace X:=xc
  letI:T2Space X:=xt
  letI:SecondCountableTopology X:=xs
  letI:ConnectedSpace X:=xn
  letI:PseudoMetricSpace X:=TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  letI:MeasurableSpace X:=borel X
  letI:BorelSpace X:=⟨rfl⟩
  letI:Nonempty X:=⟨x₀⟩
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:T2Space ↥K:=inferInstance
  intro K₀ KP Mark Lb A' F j U charts field joint Uc Lor outer u₁ seed T₀ path readG sphere priceAngle
  obtain ⟨he,hq,volume⟩:=
    c30rTod5_the_same_selected_double_chart_book_supplies_both_native_smooth_directions_and_its_own_actual_finite_volume
      C xc xt xs xn x₀ A' j charts
  letI:IsFiniteMeasure A'.volume:=volume
  let ρ:=actualFillingDoubleReflect d
  have pPage(q:Q)(oq:q∈P.source):0<(P q).val.1:=by
    rw [read q oq]
    exact positive q oq
  obtain ⟨_,_,_,_,Kedge,Redge,Bedge,_⟩:=
    c30rTod2_the_literal_reflection_of_the_same_original_comparison_cut_has_one_compact_join_with_exactly_its_two_physical_marked_rims
      d B.log c cut high sep P keep pPage
  have geoEdge:frontier (ρ '' KP)=ρ '' frontier KP:=Redge.trans (congrArg (fun s:Set X=>ρ '' s) Kedge.symm)
  have geoBand:frontier ((interior KP∪interior (ρ '' KP))ᶜ)=frontier KP∪frontier (ρ '' KP):=
    Bedge.trans (congrArg₂ (fun S₁ S₂:Set X=>S₁∪S₂) Kedge.symm Redge.symm)
  let q : X→Q := fun x=>x.val.2.val
  let V : Set X := ⋃ i,q ⁻¹' ((B.log i).source ∩ (B.log i) ⁻¹' (Ioi (m i)×ˢ(univ:Set (Ang i))))
  obtain ⟨Vo,Vband,loc⟩ :=
    c30rTod2_the_real_band_between_the_same_two_comparison_cores_lies_in_one_open_buffer_of_its_actual_deep_physical_end_labels
      d B.log m c deeper high cut.compactCut P keep ret read
  have clock : ∀ s∈Icc δ (1:ℝ),∀ p y,y∈(A'.chart p).target→
      (A'.chart p).symm y∈V→((F.G s p y)⁻¹) 0 0<0 := by
    intro s hs p y Y pV
    let x := (A'.chart p).symm y
    have xread : A'.chart p x=y := (A'.chart p).right_inv Y
    have xs : x∈(C.chart (j p)).source := (charts p) ▸ (A'.chart p).map_target Y
    have cy : C.chart (j p) x=y :=
      (congrArg (fun e:OpenPartialHomeomorph X SpaceModel=>e x) (charts p)).symm.trans xread
    obtain ⟨i,ix,deep⟩:=loc x pV
    have rx : c30rOriginalF H (N.product (0,x.val.2.val)).val<1 :=
      raw _ (N.product (0,x.val.2.val)).property
    have known:=W.actualTemporalOnItsOwnDeepRetainedPoint old terminal B m price s hs (j p) x xs rx i ix deep.le
    rw [cy] at known
    rw [field s hs]
    exact known
  have outerTime (r:ℝ) (Rr:r∈Icc δ (1:ℝ)) : ∃ p:X,F.G r p (A'.chart p p) 0 0<0 := by
    obtain ⟨p,readP⟩:=outer
    exact ⟨p,(readP ⟨r,Rr⟩).2.2⟩
  obtain ⟨act,even,_⟩:=
    c30rTod2_the_literal_original_canonical_filling_in_the_common_continuation_atlas_produces_its_same_native_reflection_and_even_solved_graphs_and_comparison_angles
      N Qe d A L R (Icc δ (1:ℝ)) W Pcap model old terminal A' F j charts field he hq Lor outerTime
  exact c30rTod2_the_same_genuine_marked_compact_filling_continues_every_positive_parameter_using_its_actual_boundary_lapse_and_only_one_measured_absolute_angle
    N Qe A' F P B.log c cut high sep keep ρ (actualFillingDouble_reflection_is_continuous_involution d).1 raw
    δ η dp dl η0 ηsmall he hq joint (fun s hs=>U ⟨s,hs⟩) Uc Lor outer x₀ u₁ seed T₀
    (fun s hs=>path ⟨s,hs⟩) geoEdge geoBand readG act (fun s hs u us=>even s hs x₀ u us) sphere V Vo Vband clock (priceAngle he)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_installed_original_double_uses_its_actual_old_seed_and_its_retained_native_page_to_continue_from_one_true_angle_per_original_mark
