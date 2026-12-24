import C30RSeatEndsTheOneOrientedR20FourFrameStokesTestRetainsTheActualSmoothReceivingProjectionAndEveryDisjointMaterialReferenceWindowOnTheSameSection
import C30RSeatEndsTheSameR20StokesCertificateAndItsActualFourDimensionalGeometricMaterialRoomsProduceTheUniqueOriginalReferencePointWithoutAnyLocalIntegralEqualitiesR3
import C30RSeatEndsTheSinglePhysicalBumpOfTheSignedSectionProducesRealDisjointAngularInverseReadersForExactlyItsOwnFrozenReferenceBranchesR6
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
private theorem entered_packet_fibre_in_true_full_radius_is_compact_and_the_reference_is_locally_injective
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}{i:edgeComponents R.sectionSet}
    (D:PhysicalReferenceForOneOriginalMark R i)(r:↥(Ioo (0:ℝ) D.a))(small:r.val<D.use)
    (q:OrbitSpace H.flow H.outside)(rim:∀y,D.b (r,y)≠q)
    (b:ℝ×↥i.val→OrbitSpace H.flow H.outside)
    (written:∀z:↥(Ioo (0:ℝ) D.a)×↥i.val,b (z.1.val,z.2)=D.b z):
    IsCompact {z:ℝ×↥i.val|z.1∈Ioo 0 r.val ∧ b z=q} ∧
    (∀z:ℝ×↥i.val,z.1∈Ioo 0 r.val→∃U:Set (ℝ×↥i.val),IsOpen U ∧ z∈U ∧ InjOn b (U∩{t|t.1∈Ioo 0 r.val})):=by
  classical
  let X:=↥(Ioo (0:ℝ) D.a)×↥i.val
  let incl:X→ℝ×↥i.val:=fun x=>(x.1.val,x.2)
  have op:Topology.IsOpenEmbedding incl:=isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  have shelf:=D.shelf r small {q} isCompact_singleton (fun y h=>rim y (mem_singleton_iff.mp h))
  have same:{z:ℝ×↥i.val|z.1∈Ioo 0 r.val ∧ b z=q} =
      {z:ℝ×↥i.val|∃ x:↥(Ioo (0:ℝ) D.a),z.1=x.val ∧ x.val<r.val ∧ D.b (x,z.2)∈({q}:Set (OrbitSpace H.flow H.outside))}:=by
    ext z
    constructor
    · rintro ⟨hz,eq⟩
      let x:↥(Ioo (0:ℝ) D.a):=⟨z.1,hz.1,hz.2.trans r.property.2⟩
      exact ⟨x,rfl,hz.2,(written (x,z.2)).symm.trans eq⟩
    · rintro ⟨x,ex,hx,qx⟩
      have zq:b (x.val,z.2)=q:=(written (x,z.2)).trans (mem_singleton_iff.mp qx)
      have rz:z.1∈Ioo (0:ℝ) r.val:=by rw [ex];exact ⟨x.property.1,hx⟩
      have identical : z=(x.val,z.2) := Prod.ext ex rfl
      exact ⟨rz,(congrArg b identical).trans zq⟩
  refine ⟨same.symm ▸ shelf,?_⟩
  intro z hz
  let x:X:=(⟨z.1,hz.1,hz.2.trans r.property.2⟩,z.2)
  obtain ⟨c,xc,_,vals⟩:=D.native x
  refine ⟨incl '' c.source,op.isOpenMap _ c.open_source,⟨x,xc,rfl⟩,?_⟩
  intro u hu w hw eq
  obtain ⟨u₀,ux,rfl⟩:=hu.1
  obtain ⟨w₀,wx,rfl⟩:=hw.1
  apply congrArg incl
  apply c.injOn ux wx
  exact (vals u₀).trans ((written u₀).symm.trans (eq.trans ((written w₀).trans (vals w₀).symm)))

/-- The local G and h below are the same actual section points and time
readings as D on its physical positive slab. Their arbitrary total
extensions have no role in the geometric hypotheses outside that slab. -/
def nativeMarkedGeometricCoverageForOneOriginalStokesWriter
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {i:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R i)
    (r:↥(Ioo (0:ℝ) D.a))(q:OrbitSpace H.flow H.outside)
    (B₀ A:ActualSpatialMetricAtlas R.sectionSet)
    (O:Set R.sectionSet)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)(K:Set SpaceModel)
    (α:ActualOriginalAngleMetricAtlas ↥i.val)(b:ℝ×↥i.val→OrbitSpace H.flow H.outside)
    (T:∀j:↥{z:ℝ×↥i.val|z.1∈Ioo 0 r.val ∧ b z=q},OriginalReferenceInverseRead α b e K 0 r.val)
    (G:ℝ×↥i.val→R.sectionSet)(h v:ℝ×↥i.val→ℝ):Prop:=
    let X:=R.sectionSet;let Y:=ℝ×↥i.val
    let L:=e.symm '' K;let π:=fun x:X=>H.actualOrbitProjection x.val
    let W:=fun z:Y=>(z.1,D.P.eval (-h z) z.2)
    (∀z:Y,z.1∈Ioo 0 r.val→π (G z)∈L→G z∈O) ∧
    ∀x∈O,π x∈L→∃(p:X)(c:OpenPartialHomeomorph X SpaceModel)(U K₀:Set SpaceModel)
        (j:↥{z:Y|z.1∈Ioo 0 r.val ∧ b z=q})(l:↥i.val)(E:Set Y),
      let a:=originalEndTrueAngularProductRoom α l
      let old:=c.source∩c ⁻¹' U;let Γ:=a.source∩a ⁻¹' U
      x∈old ∧ IsOpen U ∧ U⊆c.target ∧ old⊆O ∧ U⊆K₀ ∧ IsCompact K₀ ∧ K₀⊆a.target ∧
        (∀z∈K₀,(physicalDegreeRadiusAngleLinear z).1∈Ioo 0 r.val) ∧
        Γ⊆E ∧ InjOn G E ∧ (∀k z,W z∈(T k).T.symm '' K→z∈E) ∧
        OriginalR20GeometricMaterialTile R B₀ A e p c U α D.P l (T j).angle (T j).T G h v

/-- Registration and count for the *one and the same* original positive
radius maps. A bounded test, all inverse branches, compactness of its
fibres, and local injectivity are proved here from the original entered
packets. Only geometric and differential readings of the material
section remain to be supplied by its physical end. -/
def actualPhysicalR20InverseSheetsAndTheirSignedOneTest
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (r:∀i,↥(Ioo (0:ℝ) (D i).a))(small:∀i,(r i).val<(D i).use) : Prop :=
    let I:=edgeComponents R.sectionSet;let C:=fun i:I=>↥i.val;let Y:=fun i:I=>ℝ×C i
    let Q:=OrbitSpace H.flow H.outside;let X:=R.sectionSet
    let π:=fun x:X=>H.actualOrbitProjection x.val
    let rem:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
    letI:Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI : ∀i:I, MeasurableSpace (C i) := fun i=>borel (C i)
    letI : ∀i:I, BorelSpace (C i) := fun _=>⟨rfl⟩
    ∃(B₀ A:ActualSpatialMetricAtlas X)(O:I→Set X)(K₀:Set Q),
    IsCompact K₀ ∧ (∀i, IsOpen (O i)) ∧ Pairwise (fun i j=>Disjoint (O i) (O j)) ∧
    ∀(q:Q),q∉K₀→q∉H.actualOrbitProjection '' rem→
    ∀(α:∀i,ActualOriginalAngleMetricAtlas (C i))(b:∀i,Y i→Q),
    (∀i (z:↥(Ioo (0:ℝ) (D i).a)×C i), b i (z.1.val,z.2)=(D i).b z) →
    let B:=fun i:I=>↥{z:Y i|z.1∈Ioo 0 (r i).val ∧ b i z=q}
    ∃(e:OpenPartialHomeomorph Q SpaceModel)(W:Set Q)(f:SpaceModel→ℝ)(K:Set SpaceModel),
      q∈W ∧ IsOpen W ∧ e.symm '' K⊆W ∧ IsCompact K ∧ K⊆e.target ∧
      (∀z∉K,f z=0) ∧ (∫z,f z)=1 ∧ (∫z,actualOriginalProjectionLocalSignedScalar A π e f z ∂A.volume)=1 ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ e e.source ∧ ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target ∧
    ((∀i (j:actualSourceBranchFibre (D i) (r i).val q) (z:↥(Ioo (0:ℝ) (D i).a)×C i),
       z.1.val<(r i).val→z.2∈((α i).chart j.val.2).source→(D i).b z∈e.source→
       let a:=originalEndTrueAngularProductRoom (α i) j.val.2
       ContDiffAt ℝ ∞ ((e∘b i)∘a.symm) (a (z.1.val,z.2))) →
    ∃T:∀i,B i→OriginalReferenceInverseRead (α i) (b i) e K 0 (r i).val,
       (∀i,Pairwise fun j k=>Disjoint (T i j).T.source (T i k).T.source) ∧
       (∀i (z:↥(Ioo (0:ℝ) (D i).a)×C i), z.1.val<(r i).val→(D i).b z∈e.symm '' K→
          ∃j:B i,(z.1.val,z.2)∈(T i j).T.source) ∧
    ∀(ch:∀i,ChartedSpace (ℝ×ℝ) (C i)), letI : ∀i:I, ChartedSpace (ℝ×ℝ) (C i) := ch
    ∀(ν:∀i,Measure (C i))(h v:∀i,Y i→ℝ)(G:∀i,Y i→X),
    (∀i,IsFiniteMeasure (ν i))→
    (∀i,SamePhysicalReferenceChartCount (D i).P.eval (α i) (ν i))→
    (∀i,Measurable (G i))→(∀i,Measurable (h i))→(∀i,Measurable (v i))→
    (∀i j,(ν i).restrict ((α i).chart j).source=((α i).localMeasure j).restrict ((α i).chart j).source)→
    (∀i t,∃φ:C i≃ₜC i,(∀y,φ y=(D i).P.eval t y) ∧ (α i).Isometry φ)→
    (∀i,ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun z:ℝ×C i=>(D i).P.eval z.1 z.2))→
    (∀i k,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ ((α i).chart k) ((α i).chart k).source)→
    (∀i k,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ ((α i).chart k).symm ((α i).chart k).target)→
    (∀i k y,y∈((α i).chart k).target→0<(α i).realDensity k y)→
    (∀i,ContinuousOn (h i) {z|z.1∈Ioo 0 (r i).val})→
    (∀i,ContinuousOn (v i) {z|z.1∈Ioo 0 (r i).val})→
    (∀i t,t∈Ioo 0 (r i).val→∀y,HasDerivAt (fun s=>h i (t,(D i).P.eval s y)) (v i (t,y)) 0)→
    (∀i (x:↥(Ioo (0:ℝ) (D i).a)×C i),x.1.val<(r i).val→
       (G i (x.1.val,x.2)).val=(D i).g x ∧ h i (x.1.val,x.2)=(D i).h (x.1.val,x.2))→
    (∀i,nativeMarkedGeometricCoverageForOneOriginalStokesWriter R (D i) (r i) q B₀ A (O i) e K (α i) (b i) (T i) (G i) (h i) (v i)) →
    ∃! z:(i:I)×Y i,z.2.1∈Ioo 0 (r z.1).val ∧ b z.1 z.2=q)

theorem the_one_genuine_R20_test_and_all_the_inverse_readers_of_its_own_named_material_references_have_no_independent_fibre_shelf_branch_data_or_weighted_mass_hypothesis
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (D:∀i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (r:∀i,↥(Ioo (0:ℝ) (D i).a))(small:∀i,(r i).val<(D i).use) : actualPhysicalR20InverseSheetsAndTheirSignedOneTest R D r small :=by
  unfold actualPhysicalR20InverseSheetsAndTheirSignedOneTest
  classical
  intro I C Y Q X π rem
  letI :Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI : ∀i:I, MeasurableSpace (C i) := fun i=>borel (C i)
  letI : ∀i:I, BorelSpace (C i) := fun _=>⟨rfl⟩
  obtain ⟨B₀,A,E,O,K₀,ck,oo,os,rim,sg,receives,frame,genuine⟩:=
    the_actual_R20_degree_one_test_with_all_its_recorded_disjoint_inverse_branch_windows_has_its_own_smooth_receiving_projection_and_four_dimensional_orientation_everywhere_on_its_real_target R D r small
  refine ⟨B₀,A,O,K₀,ck,oo,os,?_⟩
  intro q qk qr α b written B
  let Z:=fun (i:I)(j:actualSourceBranchFibre (D i) (r i).val q)=>
    {z:↥(Ioo (0:ℝ) (D i).a)×C i|z.1.val<(r i).val ∧ z.2∈((α i).chart j.val.2).source}
  have zz(i:I)(j:actualSourceBranchFibre (D i) (r i).val q):IsOpen (Z i j) ∧ j.val∈Z i j:=by
    refine ⟨(isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          (((α i).chart j.val.2).open_source.preimage continuous_snd),j.property.1,?_⟩
    exact (α i).centered j.val.2
  obtain ⟨e,W,f,K,ee,_,qw,wo,existing,fc,kc,kt,off,_,_,unit,within,zoff,degree,coreAway,_⟩:=
    genuine q qk qr Z zz
  refine ⟨e,W,f,K,qw,wo,within,kc,kt,off,unit,degree,(receives e ee).1,(receives e ee).2.1,?_⟩
  intro phys
  have get(i:I):∃T:B i→OriginalReferenceInverseRead (α i) (b i) e K 0 (r i).val,
      Pairwise (fun j k=>Disjoint (T j).T.source (T k).T.source) ∧
      ∀x:↥(Ioo (0:ℝ) (D i).a)×C i,x.1.val<(r i).val→(D i).b x∈e.symm '' K→∃j:B i,(x.1.val,x.2)∈(T j).T.source:=by
    obtain ⟨T,dis,_,all⟩:=the_common_physical_signed_test_reads_every_frozen_inverse_branch_in_its_own_genuine_angular_chart_with_actual_disjoint_support
      (D i) (r i).val (r i).property.2.le q (b i) (written i) (α i) e W K kt within 0 (r i).val
      (Z i) (fun j=>j.val.2) (existing i) (fun j z h=>⟨⟨z.1.property.1,h.1⟩,h.2⟩) (fun j z h=>phys i j z h.1 h.2)
    exact ⟨T,dis,all⟩
  choose T apart capture using get
  refine ⟨T,apart,capture,?_⟩
  intro ch
  letI : ∀i:I, ChartedSpace (ℝ×ℝ) (C i) := ch
  intro ν h v G nfinite prices gm hm vm localν iso move fw bw den hc vc slopes same marked
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  let roster:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI :Fintype I:=@Fintype.ofFinite I roster.1.to_subtype
  letI (i:I):T2Space (C i):=inferInstanceAs (T2Space ↥i.val)
  letI (i:I):CompactSpace (C i):=by
    obtain ⟨l,eq⟩:=i.property
    exact isCompact_iff_compactSpace.mp (eq ▸ (roster.2.1 l).2.1)
  letI (i:I):SecondCountableTopology (C i):=ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=C i)
  letI (i:I):IsFiniteMeasure (ν i):=nfinite i
  have sf(i:I):IsCompact {z:Y i|z.1∈Ioo 0 (r i).val ∧ b i z=q} ∧
      (∀z:Y i,z.1∈Ioo 0 (r i).val→∃U:Set (Y i),IsOpen U ∧ z∈U ∧ InjOn (b i) (U∩{t|t.1∈Ioo 0 (r i).val})):=
    entered_packet_fibre_in_true_full_radius_is_compact_and_the_reference_is_locally_injective (D i) (r i) (small i) q
      (fun y eq=>qk (eq ▸ rim i y)) (b i) (written i)
  let w:=fun (i:I)(z:Y i)=>(z.1,(D i).P.eval (-h i z) z.2)
  have pay(i:I)(j:B i)(z:Y i)(hz:w i z∈(T i j).T.symm '' K):G i z∈O i ∧ π (G i z)=b i (w i z):=by
    obtain ⟨k,kk,ez⟩:=hz
    have tar := (T i j).covers kk
    have src : w i z∈(T i j).T.source:=ez ▸ (T i j).T.map_target tar
    have rad:z.1∈Ioo 0 (r i).val:=((T i j).domain _ src).2
    let x:↥(Ioo (0:ℝ) (D i).a)×C i:=(⟨z.1,rad.1,rad.2.trans (r i).property.2⟩,z.2)
    have facts:=same i x rad.2
    have actual:π (G i z)=b i (w i z):=by
      calc
        _=H.actualOrbitProjection ((D i).g x):=congrArg H.actualOrbitProjection facts.1
        _=(D i).b (x.1,(D i).P.eval (-h i (x.1.val,x.2)) x.2):=by
          rw [facts.2];exact ((D i).present x (rad.2.trans (small i))).2
        _=b i (w i z):=(written i _).symm
    have fk : e (b i (w i z))=k:=
      ((T i j).native _ src).2.symm.trans ((congrArg (T i j).T ez).symm.trans ((T i j).T.right_inv tar))
    have member:π (G i z)∈e.symm '' K:=by
      refine ⟨k,kk,?_⟩
      rw [←fk,e.left_inv ((T i j).native _ src).1,actual]
    exact ⟨(marked i).1 z rad member,actual⟩
  apply the_actual_global_R20_Stokes_test_and_genuine_spacetime_writers_on_its_material_rooms_pay_the_unique_zero_time_reference_point_by_summing_their_own_physical_signed_branches R q C (fun i=>(r i).val) b
    (fun i=>(sf i).1) (fun i=>(sf i).2) B₀ A e f K (frame e ee) (receives e ee).2.2 sg fc.continuous kc kt off unit zoff (degree.trans unit.symm)
    {x|∀i,x∉O i} O coreAway os (fun x hx=>by simpa only [mem_setOf_eq,not_forall,not_not] using hx)
    α ν (fun i=>(D i).P) h v G nfinite (fun i=>by infer_instance) prices gm hm vm localν iso move fw bw den
    (fun _=>0) (fun i=>(r i).val) (fun i=>(r i).property.1) hc vc slopes T apart pay
  exact fun i=>(marked i).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_genuine_R20_test_and_all_the_inverse_readers_of_its_own_named_material_references_have_no_independent_fibre_shelf_branch_data_or_weighted_mass_hypothesis
