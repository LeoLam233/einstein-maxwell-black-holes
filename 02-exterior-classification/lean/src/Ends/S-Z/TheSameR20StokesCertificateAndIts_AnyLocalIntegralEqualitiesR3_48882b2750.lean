import C30RSeatEndsOneGenuinePrecompactOldGraphRoomAndItsNativeMaterialAreaPayBothWeightedLocalStokesIntegrabilityPricesForEveryBorelPartOfTheOriginalSectionR2
import C30RSeatEndsTheSignedUnitTestOnTheOriginalR20SectionCountsTheTrueZeroTimeReferenceFibreByAddingItsActualFiniteInverseChartsWithTheirOwnPhysicalClockCorrectionsR3

open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The geometric data of one bounded material room of the original section.
The same local source and target readers describe the moving re-cut, its
frozen reference and the sign of its true physical time direction. No
assertion about the value of an integral is a field. -/
def OriginalR20GeometricMaterialTile
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C](B₀ A:ActualSpatialMetricAtlas R.sectionSet)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (p:R.sectionSet)(c:OpenPartialHomeomorph R.sectionSet SpaceModel)(U:Set SpaceModel)
    (α:ActualOriginalAngleMetricAtlas C)(P:StationaryFlow C)(i j:C)
    (T:OpenPartialHomeomorph (ℝ×C) SpaceModel)(G:ℝ×C→R.sectionSet)(h v:ℝ×C→ℝ):Prop:=
    let ι:=fun z:R.sectionSet=>z.val.val;let π:=fun z:R.sectionSet=>H.actualOrbitProjection z.val
    let D:=physicalDegreeRadiusAngleLinear
    let ei:=α.chart i;let ej:=α.chart j
    let point:=fun x:SpaceModel=>((D x).1,ei.symm (D x).2)
    let warp:=fun z:ℝ×C=>(z.1,P.eval (-h z) z.2)
    let hw:=h∘point;let F:=fun z:ℝ×SpaceModel=>T ((D z.2).1,P.eval z.1 (point z.2).2)
    MapsTo c.symm U (A.chart p).source ∧ MapsTo (π∘c.symm) U e.source ∧
    (∀x∈U,(D x).2∈ei.target ∧ (warp (point x)).2∈ej.source ∧ warp (point x)∈T.source) ∧
    (∀x∈U,G (point x)=c.symm x ∧ e (π (c.symm x))=T (warp (point x))) ∧
    (∀x∈U,DifferentiableAt ℝ ((A.chart p)∘c.symm) x ∧ DifferentiableAt ℝ hw x) ∧
    (∀x∈U,HasDerivAt (fun t:ℝ=>h ((point x).1,P.eval t (point x).2)) (v (point x)) 0) ∧
    (∀x∈U,∃(j:SpaceTimeModel→M)(ref:SpaceModel→H.actualOutsideOpen)
        (hh:SpaceModel→ℝ)(ζ:ℝ)(u:ℝ→SpaceModel),let χ:=c.symm;let z:=restTimeWrittenSlice 0 x
        hh x=0 ∧ DifferentiableAt ℝ hh x ∧ ContinuousAt χ x ∧
        DifferentiableAt ℝ ((B₀.chart (χ x))∘χ) x ∧
        ContMDiffAt NativeSpaceTimeModel STModel ∞ j z ∧ Injective (mfderiv NativeSpaceTimeModel STModel j z) ∧
        ContMDiffAt NativeSpaceModel STModel ∞ ref x ∧ H.actualOrbitProjection (ref x)∈e.source ∧
        ((ι∘χ)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice (hh y) y)) ∧
        ((fun y=>(ref y).val)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice 0 y)) ∧
        u 0=x ∧ DifferentiableAt ℝ u 0 ∧
        ((fun t:ℝ=>H.flow.eval t (j z))=ᶠ[𝓝 0] fun t=>j (restTimeWrittenSlice (ζ*t) (u t))) ∧
        ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x ∧
        ((∃d:M→ℝ, MDifferentiableAt STModel RModel d (ι (χ x)) ∧
         (0:ℝ)<(mfderiv STModel RModel d (ι (χ x)) (H.timeDirection (ι (χ x))) : ℝ) ∧
         0<ζ*fderiv ℝ (d∘j) z (eAxis 0) ∧ ((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0)) ∨
        FutureCausal H.g H.timeDirection (j z) (ζ • mfderiv NativeSpaceTimeModel STModel j z (eAxis 0))) ∧
        ((fun y:SpaceModel=>F (-hw x,y))=ᶠ[𝓝 x] fun y=>e (H.actualOrbitProjection (ref y))))

/-- The complete finite disjoint inverse-sheet sum on the actual R20
section uses only old-space smooth chart data, true stationary differential,
the registered orientation and roomwise space-time four-frames. Every
local weighted integral, the signed mass +1 on each branch, and the unique
global counting point are derived, even at a critical angular re-cut. -/
theorem the_actual_global_R20_Stokes_test_and_genuine_spacetime_writers_on_its_material_rooms_pay_the_unique_zero_time_reference_point_by_summing_their_own_physical_signed_branches
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (q:OrbitSpace H.flow H.outside){I:Type*}[Fintype I](C:I→Type*)
    [∀i,TopologicalSpace (C i)][∀i,MeasurableSpace (C i)][∀i,BorelSpace (C i)][∀i,T2Space (C i)][∀i,SecondCountableTopology (C i)]
    [∀i,ChartedSpace (ℝ×ℝ) (C i)]
    (ρ:I→ℝ)(b:∀i,ℝ×C i→OrbitSpace H.flow H.outside)
    (compact:∀i,IsCompact {z:ℝ×C i|z.1∈Ioo 0 (ρ i) ∧ b i z=q})
    (locInv:∀i,∀z:ℝ×C i,z.1∈Ioo 0 (ρ i)→∃U:Set (ℝ×C i),IsOpen U ∧ z∈U ∧ InjOn (b i) (U∩{t|t.1∈Ioo 0 (ρ i)})):
    let X:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside;let π:=fun x:X=>H.actualOrbitProjection x.val
    let Y:=fun i=>ℝ×C i;let B:=fun i=>↥{z:Y i|z.1∈Ioo 0 (ρ i) ∧ b i z=q}
    letI :Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    ∀(B₀ B':ActualSpatialMetricAtlas X)(e:OpenPartialHomeomorph Q SpaceModel)
      (f:SpaceModel→ℝ)(K:Set SpaceModel),
    OriginalR20FrameOrientationRead R B₀ B' e →
    (∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting B' (e∘π) p)
      (actualOriginalLocalProjectionChartDomain B' (π ⁻¹' e.source) p)) →
    (∀p q x,x∈(B'.chart p).source∩(B'.chart q).source→0<(actualSpatialJacobian (B'.transition p q) (B'.chart p x)).det) →
    Continuous f→IsCompact K→K⊆e.target→(∀z∉K,f z=0)→(∫z,f z)=1→
    let L:=e.symm '' K;let F:=actualOriginalProjectionLocalSignedScalar B' π e f
    (∀x,π x∉L→F x=0)→ (∫z,F z ∂B'.volume) = (∫z,f z) →
    ∀(core:Set X)(O:I→Set X),Disjoint (π '' core) L→
       Pairwise (fun i j=>Disjoint (O i) (O j))→(∀x∉core,∃i,x∈O i)→
    ∀(α:∀i,ActualOriginalAngleMetricAtlas (C i))(ν:∀i,Measure (C i))
      (P:∀i,StationaryFlow (C i))(h v:∀i,Y i→ℝ)(G:∀i,Y i→X),
    (∀i,IsFiniteMeasure (ν i))→(∀i,IsFiniteMeasureOnCompacts ((volume:Measure ℝ).prod (ν i)))→
    (∀i,SamePhysicalReferenceChartCount (P i).eval (α i) (ν i))→
    (∀i,Measurable (G i))→(∀i,Measurable (h i))→(∀i,Measurable (v i))→
    (∀i j,(ν i).restrict ((α i).chart j).source=((α i).localMeasure j).restrict ((α i).chart j).source)→
    (∀i t,∃φ:C i≃ₜC i,(∀y,φ y=(P i).eval t y) ∧ (α i).Isometry φ)→
    (∀i,ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun z:ℝ×C i=>(P i).eval z.1 z.2))→
    (∀i k,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ ((α i).chart k) ((α i).chart k).source)→
    (∀i k,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ ((α i).chart k).symm ((α i).chart k).target)→
    (∀i k y,y∈((α i).chart k).target→0<(α i).realDensity k y)→
    ∀lo hi:I→ℝ,(∀i,lo i<hi i)→
    (∀i,ContinuousOn (h i) {z|z.1∈Ioo (lo i) (hi i)})→
    (∀i,ContinuousOn (v i) {z|z.1∈Ioo (lo i) (hi i)})→
    (∀i r,r∈Ioo (lo i) (hi i)→∀y,HasDerivAt (fun t=>h i (r,(P i).eval t y)) (v i (r,y)) 0)→
    ∀D:∀i,B i→OriginalReferenceInverseRead (α i) (b i) e K (lo i) (hi i),
    let μ:=fun i=>(volume:Measure ℝ).prod (ν i)
    let W:=fun i (z:Y i)=>(z.1,(P i).eval (-h i z) z.2)
    (∀i,Pairwise fun j k=>Disjoint (D i j).T.source (D i k).T.source)→
    (∀i j z,W i z∈(D i j).T.symm '' K→G i z∈O i ∧ π (G i z)=b i (W i z))→
    (∀i,∀x∈O i,π x∈L→∃(p:X)(c:OpenPartialHomeomorph X SpaceModel)(U K₀:Set SpaceModel)
          (j:B i)(l:C i)(E:Set (Y i)),
        let a:=originalEndTrueAngularProductRoom (α i) l
        let old:=c.source∩c ⁻¹' U;let Γ:=a.source∩a ⁻¹' U
        x∈old ∧ IsOpen U ∧ U⊆c.target ∧ old⊆O i ∧ U⊆K₀ ∧ IsCompact K₀ ∧ K₀⊆a.target ∧
          (∀z∈K₀,(physicalDegreeRadiusAngleLinear z).1∈Ioo (lo i) (hi i)) ∧
          Γ⊆E ∧ InjOn (G i) E ∧ (∀k z,W i z∈(D i k).T.symm '' K→z∈E) ∧
          OriginalR20GeometricMaterialTile R B₀ B' e p c U (α i) (P i) l (D i j).angle (D i j).T (G i) (h i) (v i))→
    ∃! z:(i:I)×Y i,z.2.1∈Ioo 0 (ρ z.1) ∧ b z.1 z.2=q:=by
  classical
  intro X Q π Y B
  letI :Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  intro B₀ B' e f K frame cd sg fc kc kt off unit L F zero stokes core O away sep served α ν P h v G finiteμ localμ prices gm hm vm areas isom motion chart invchart den lo hi intervals hc vc slope reads μ W apart link rooms
  letI:∀i,IsFiniteMeasure (ν i):=finiteμ
  letI:∀i,IsFiniteMeasureOnCompacts (μ i):=localμ
  apply the_actual_R20_signed_Stokes_receipt_and_the_material_read_on_one_active_reference_chart_at_each_event_give_exactly_one_true_zero_time_reference_point_over_the_deep_original_orbit
    R q C ρ b compact locInv B' e f K fc kc kt off unit zero stokes core O away sep served α ν (fun i=>(P i).eval) h v G (fun i=>(P i).zero) prices gm lo hi intervals hc vc slope reads apart link
  intro i x xo xl
  obtain ⟨p,c,U,K₀,j,l,E,xu,uo,ut,os,uk,kc₀,kdom,rad,ge,inj,supp,geom⟩:=rooms i x xo xl
  let α₀:=α i;let D:=physicalDegreeRadiusAngleLinear;let ei:=α₀.chart l
  let a:=originalEndTrueAngularProductRoom α₀ l
  let point:=fun z:SpaceModel=>((D z).1,ei.symm (D z).2)
  let Γ:=a.source∩a ⁻¹' U
  have gop:IsOpen Γ:=a.continuousOn.isOpen_inter_preimage a.open_source uo
  have ut':U⊆a.target:=uk.trans kdom
  obtain ⟨ws,we,data,real,diff,der,mat⟩:=geom
  have maps:MapsTo (W i) Γ (reads i j).T.source:=by
    intro z hz
    have hh:point (a z)=z:=a.left_inv hz.1
    exact hh ▸ (data _ hz.2).2.2
  have onto:c.source∩c ⁻¹' U⊆G i '' Γ:=by
    intro z hz
    refine ⟨point (c z),⟨a.map_target (ut' hz.2),?_⟩,?_⟩
    · change a (a.symm (c z))∈U
      rw [a.right_inv (ut' hz.2)]
      exact hz.2
    · exact (real _ hz.2).1.trans (c.left_inv hz.1)
  refine ⟨c.source∩c ⁻¹' U,Γ,E,j,xu,c.continuousOn.isOpen_inter_preimage c.open_source uo,os,gop.measurableSet,maps,ge,inj,onto,supp,?_⟩
  intro g cg _ same Z zm _
  let ψ:=Z.indicator (fun _:X=>(1:ℝ))
  let raw:=fun z:Y i=>(1-v i z)*g (W i z)
  let slab:Set (Y i):={z|z.1∈Ioo (lo i) (hi i)}
  have act:Continuous (fun z:ℝ×C i=>(P i).eval z.1 z.2):=(motion i).continuous
  have wa:ContinuousOn (W i) slab:=continuous_fst.continuousOn.prodMk (act.comp_continuousOn ((hc i).neg.prodMk continuous_snd.continuousOn))
  have wfm:Measurable (W i):=measurable_fst.prodMk (act.measurable.comp ((hm i).neg.prodMk measurable_snd))
  have rm:Measurable raw:=(measurable_const.sub (vm i)).mul (cg.measurable.comp wfm)
  have reg:ContinuousOn raw (point '' K₀):=((continuousOn_const.sub (vc i)).mul (cg.comp_continuousOn wa)).mono (by rintro _ ⟨z,h,rfl⟩;exact rad z h)
  have prc:ContinuousOn (fun z:SpaceModel=>α₀.realDensity l (D z).2) K₀:=(α₀.densityContinuous l).comp (continuous_snd.comp D.continuous).continuousOn (by
    intro z hz; have he:=kdom hz
    change (originalEndActualRadiusAngleHomeo z).2∈((α i).chart l).target
    simpa [a,originalEndTrueAngularProductRoom,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.prod_target,D,ei] using he)
  obtain ⟨mw,iw,im⟩:=an_indicator_of_any_Borel_piece_of_the_physical_section_preserves_the_two_true_local_integrability_prices_in_a_compact_material_chart
    (μ i) volume (G i) (gm i) c a point (fun z=>α₀.realDensity l (D z).2) raw U K₀ uo uk kc₀ kdom ut (fun _ _=>rfl) (fun x hx=>(real x hx).1) prc reg rm Z zm
  exact the_genuine_material_source_chart_reads_the_signed_R20_test_from_its_original_flow_defining_germ_and_one_fixed_time_reference_on_every_bounded_measurable_piece
    R B₀ B' e frame cd sg p c U uo ut ws we α₀ (ν i) (areas i) (P i) l (reads i j).angle (reads i j).T (G i) (h i) (v i) g f fc K kc kt off ψ (measurable_const.indicator zm)
    (isom i) (motion i) (chart i) (invchart i) (reads i j).regular same (den i (reads i j).angle) data real diff der mat mw iw im
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_global_R20_Stokes_test_and_genuine_spacetime_writers_on_its_material_rooms_pay_the_unique_zero_time_reference_point_by_summing_their_own_physical_signed_branches
