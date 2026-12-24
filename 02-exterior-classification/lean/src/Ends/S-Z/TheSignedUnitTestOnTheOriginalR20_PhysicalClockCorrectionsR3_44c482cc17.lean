import C30RSeatEndsEveryInverseBranchOfTheActualZeroTimeReferenceContributesOneWithTheSameSignAfterItsPhysicalAngularClockDrift
import C30RSeatEndsTheSameOldSectionChartMeasuresEveryActualReferencePreimageWithoutEverInvertingTheMovingAngularMapR3

open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Data of one reference inverse in the receiving chart used for the actual
Stokes test. Its coordinates are those of the zero-time reference, never
those of the radius-dependent re-cut. -/
structure OriginalReferenceInverseRead {C Q:Type*}[TopologicalSpace C][TopologicalSpace Q]
    (α:ActualOriginalAngleMetricAtlas C) (b:ℝ×C→Q)
    (e:OpenPartialHomeomorph Q SpaceModel) (K:Set SpaceModel)(lo hi:ℝ) where
  angle : C
  T : OpenPartialHomeomorph (ℝ×C) SpaceModel
  domain : ∀z∈T.source,z.2∈(α.chart angle).source ∧ z.1∈Ioo lo hi
  regular : ContDiffOn ℝ ∞ (fun w=>T ((originalEndTrueAngularProductRoom α angle).symm w))
    (((originalEndTrueAngularProductRoom α angle).symm.trans T).source)
  covers : K⊆T.target
  native : ∀z∈T.source,b z∈e.source ∧ T z=e (b z)

def OriginalReferenceInverseRead.density {C Q:Type*}[TopologicalSpace C][TopologicalSpace Q]
    {α:ActualOriginalAngleMetricAtlas C}{b:ℝ×C→Q}
    {e:OpenPartialHomeomorph Q SpaceModel}{K:Set SpaceModel}{lo hi:ℝ}
    (D:OriginalReferenceInverseRead α b e K lo hi)(f:SpaceModel→ℝ)(z:ℝ×C):ℝ:=
  |(fderiv ℝ (fun w=>D.T ((originalEndTrueAngularProductRoom α D.angle).symm w))
    (originalEndTrueAngularProductRoom α D.angle z)).det| * f (D.T z)/α.realDensity D.angle (α.chart D.angle z.2)

/-- The actual unweighted mass, the mass after angular drift, and the
sum over all actual inverse sheets are all conclusions here, not
hypotheses. The only local integral read is on a SINGLE known source
chart for one test, paired with that same chart's ordinary density.
The atlas B' and its test are parameters so one can use literally
the B' tied to the physical future four-frame in the original Stokes
receipt, with no re-selection of either source orientation or target.

The source map G need only be injective on each true MATERIAL source
slab. The angular map W may have critical points and need not be an
open map. The physical equations pi(G(s,y))=b(W(s,y)) and membership
in the corresponding separated collar are only used on the actual
supports of the reference branches. -/
theorem the_actual_R20_signed_Stokes_receipt_and_the_material_read_on_one_active_reference_chart_at_each_event_give_exactly_one_true_zero_time_reference_point_over_the_deep_original_orbit
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (q:OrbitSpace H.flow H.outside){I:Type*}[Fintype I](C:I→Type*)
    [∀i,TopologicalSpace (C i)][∀i,MeasurableSpace (C i)]
    (ρ:I→ℝ)(b:∀i,ℝ×C i→OrbitSpace H.flow H.outside)
    (compact:∀i,IsCompact {z:ℝ×C i|z.1∈Ioo 0 (ρ i) ∧ b i z=q})
    (locInv:∀i,∀z:ℝ×C i,z.1∈Ioo 0 (ρ i)→∃U:Set (ℝ×C i),IsOpen U ∧ z∈U ∧ InjOn (b i) (U∩{t|t.1∈Ioo 0 (ρ i)})):
    let X:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside;let π:=fun x:X=>H.actualOrbitProjection x.val
    let Y:=fun i=>ℝ×C i;let B:=fun i=>↥{z:Y i|z.1∈Ioo 0 (ρ i) ∧ b i z=q}
    letI :Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    ∀(B':ActualSpatialMetricAtlas X)(e:OpenPartialHomeomorph Q SpaceModel)
      (f:SpaceModel→ℝ)(K:Set SpaceModel),
    Continuous f→IsCompact K→K⊆e.target→(∀z∉K,f z=0)→(∫z,f z)=1→
    let L:=e.symm '' K;let F:=actualOriginalProjectionLocalSignedScalar B' π e f
    (∀x,π x∉L→F x=0)→ (∫z,F z ∂B'.volume) = (∫z,f z) →
    ∀(core:Set X)(O:I→Set X),Disjoint (π '' core) L→
       Pairwise (fun i j=>Disjoint (O i) (O j))→(∀x∉core,∃i,x∈O i)→
    ∀(α:∀i,ActualOriginalAngleMetricAtlas (C i))(ν:∀i,Measure (C i))
      (P:∀i,ℝ→C i→C i)(h v:∀i,Y i→ℝ)(G:∀i,Y i→X),
    (∀i z,P i 0 z=z)→(∀i,SamePhysicalReferenceChartCount (P i) (α i) (ν i))→
    (∀i,Measurable (G i))→
    ∀lo hi:I→ℝ,(∀i,lo i<hi i)→
    (∀i,ContinuousOn (h i) {z|z.1∈Ioo (lo i) (hi i)})→
    (∀i,ContinuousOn (v i) {z|z.1∈Ioo (lo i) (hi i)})→
    (∀i r,r∈Ioo (lo i) (hi i)→∀y,HasDerivAt (fun t=>h i (r,P i t y)) (v i (r,y)) 0)→
    ∀D:∀i,B i→OriginalReferenceInverseRead (α i) (b i) e K (lo i) (hi i),
    let μ:=fun i=>(volume:Measure ℝ).prod (ν i)
    let W:=fun i (z:Y i)=>(z.1,P i (-h i z) z.2)
    (∀i,Pairwise fun j k=>Disjoint (D i j).T.source (D i k).T.source)→
    (∀i j z,W i z∈(D i j).T.symm '' K→G i z∈O i ∧ π (G i z)=b i (W i z))→
    (∀i,∀x∈O i,π x∈L→
       ∃(U:Set X)(Γ E:Set (Y i))(j:B i),x∈U ∧ IsOpen U ∧ U⊆O i ∧ MeasurableSet Γ ∧
         MapsTo (W i) Γ (D i j).T.source ∧ Γ⊆E ∧ InjOn (G i) E ∧ U⊆G i '' Γ ∧
         (∀k z,W i z∈(D i k).T.symm '' K→z∈E) ∧
         ∀g:Y i→ℝ,Continuous g→HasCompactSupport g→EqOn g ((D i j).density f) (D i j).T.source→
         ∀Z:Set X,MeasurableSet Z→Z⊆U→let ψ:=Z.indicator (fun _:X=>(1:ℝ))
           (∫z in U,ψ z*F z ∂B'.volume)=∫s in Γ,ψ (G i s)*((1-v i s)*g (W i s)) ∂μ i)→
    ∃! z:(i:I)×Y i,z.2.1∈Ioo 0 (ρ z.1) ∧ b z.1 z.2=q:=by
  classical
  intro X Q π Y B
  letI :Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  letI :∀i,Finite (B i):=fun i=>(compact_genuine_local_inverse_fibre_is_finite
    {w:Y i|w.1∈Ioo 0 (ρ i)} (b i) q (compact i) (locInv i)).to_subtype
  letI :∀i,Fintype (B i):=fun i=>Fintype.ofFinite (B i)
  intro B' e f K fc kc kt off unit L F zero stokes core O away sep served α ν P h v G idP prices gm lo hi intervals hc vc slope D μ W apart link rooms
  have kg(i)(j:B i):∃g:Y i→ℝ,Continuous g ∧ HasCompactSupport g ∧
      (∀z∉(D i j).T.symm '' K,g z=0) ∧ EqOn g ((D i j).density f) (D i j).T.source ∧
      Integrable g (μ i) ∧ (∫z,g z ∂μ i)=1 ∧
      Integrable (fun z=>(1-v i z)*g (W i z)) (μ i) ∧
      (∫z,(1-v i z)*g (W i z) ∂μ i)=∫z,g z ∂μ i:=
    one_actual_reference_chart_pays_its_own_unweighted_and_signed_recut_unit_masses_with_one_common_density
      (P i) (idP i) (α i) (ν i) (prices i) (lo i) (hi i) (intervals i) (h i) (v i) (hc i) (vc i)
       (slope i) (D i j).angle (D i j).T (D i j).domain (D i j).regular f fc K kc (D i j).covers off unit
  choose g cg compactg support values integr mass warp wmass using kg
  have hit(i)(j:B i)(z:Y i)(ne:g i j z≠0):z∈(D i j).T.symm '' K:=by
    by_contra no
    exact ne (support i j z no)
  have src(i)(j:B i)(z:Y i)(own:z∈(D i j).T.symm '' K):z∈(D i j).T.source:=by
    obtain ⟨x,hx,rfl⟩:=own
    exact (D i j).T.map_target ((D i j).covers hx)
  have reference(i)(j:B i)(z:Y i)(ne:g i j z≠0):b i z∈L:=by
    obtain ⟨x,hx,eq⟩:=hit i j z ne
    have inSrc:=src i j z (hit i j z ne)
    obtain ⟨be,te⟩:=(D i j).native z inSrc
    have back:e (b i z)=x:=te.symm.trans (eq ▸ (D i j).T.right_inv ((D i j).covers hx))
    exact ⟨x,hx,back ▸ e.left_inv be⟩
  have lc:IsCompact L:=kc.image_of_continuousOn (e.symm.continuousOn.mono kt)
  have total:(∫z,F z ∂B'.volume)=1:=stokes.trans unit
  have fi:Integrable F B'.volume:=by
    by_contra no
    exact one_ne_zero (total.symm.trans (integral_undef no))
  have count:Fintype.card (Sigma B)=1:=
    originalEnd_one_true_compact_test_outside_the_image_of_the_source_core_constructs_its_own_finite_source_chart_ledger_and_has_precisely_one_physical_reference_inverse_branch
       Y B π R.proper L lc O sep core away served B'.volume μ G gm F fi zero total b v W g
       reference (fun i j z ne=>link i j z (hit i j _ ne)) mass (fun i j=>⟨warp i j,wmass i j⟩) (by
         intro i x inside deep
         obtain ⟨U,Γ,E,j,xu,uo,own,γm,active,sub,inj,onto,slab,single⟩:=rooms i x inside deep
         refine ⟨U,xu,uo,own,?_⟩
         have read:=the_true_old_section_parameterization_and_disjoint_reference_inverse_charts_turn_one_weighted_material_test_into_the_full_measurable_source_piece_of_the_actual_fibre_count
           B'.volume (μ i) (G i) (gm i) (W i) U Γ E (fun k=>(D i k).T.source) j (fun _=>1) (v i) F (g i)
           uo.measurableSet γm active (apart i)
           (fun k z no=>support i k z (fun hx=>no (src i k z hx)))
           (fun k z ne=>slab k z (hit i k _ ne)) inj sub onto
           (single (g i j) (cg i j) (compactg i j) (values i j))
         simpa only [tsum_fintype] using read)
  obtain ⟨root,only⟩:=Fintype.card_eq_one_iff.mp count
  refine ⟨⟨root.1,root.2.val⟩,root.2.property,?_⟩
  rintro ⟨i,w⟩ hw
  exact congrArg (fun t:Sigma B=>(⟨t.1,t.2.val⟩:Sigma Y)) (only ⟨i,⟨w,hw⟩⟩)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_R20_signed_Stokes_receipt_and_the_material_read_on_one_active_reference_chart_at_each_event_give_exactly_one_true_zero_time_reference_point_over_the_deep_original_orbit
