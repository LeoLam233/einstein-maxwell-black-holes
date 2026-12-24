import C30RSeatEndsPhysicalOrbitUnitTest
import C30RSeatEndsDegreeCompactCount
open Set Filter Function Topology MeasureTheory
open scoped BigOperators ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.SpinClifford
noncomputable section

/-- No enumeration of branches is assumed. Local injectivity on the genuine
positive-radius half of the reference collar isolates each actual inverse
point, and compactness of that fibre makes their number finite. -/
theorem compact_genuine_local_inverse_fibre_is_finite
    {X Q:Type*}[TopologicalSpace X](D:Set X)(b:X→Q)(q:Q)
    (c:IsCompact {x:X|x∈D ∧ b x=q})
    (native:∀x∈D,∃U:Set X,IsOpen U ∧ x∈U ∧ InjOn b (U∩D)):
    {x:X|x∈D ∧ b x=q}.Finite:=by
  classical
  let T:Set X:={x:X|x∈D∧b x=q}
  choose U o mem inj using fun p:T=>native p.val p.property.1
  obtain ⟨J,covers⟩:=c.elim_finite_subcover U o (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  refine (J.image (fun p:T=>p.val)).finite_toSet.subset ?_
  intro x hx
  obtain ⟨p,hit⟩:=mem_iUnion.mp (covers hx)
  obtain ⟨pj,inside⟩:=mem_iUnion.mp hit
  exact Finset.mem_image.mpr ⟨p,pj,(inj p ⟨inside,hx.1⟩ ⟨mem p,p.property.1⟩ (hx.2.trans p.property.2.symm)).symm⟩

/-- The counted index is literally a tagged inverse point in 0<r<rᵢ of
the SAME marked deep orbit q. The R20 section, not a numerical degree
input, provides its own compact unit test at that orbit. Only local
integral readings on native collar rooms remain to be supplied by their
physical coordinates. -/
theorem the_genuine_degree_one_R20_section_counts_actual_positive_radius_preimages_of_one_deep_original_orbit_without_a_prior_enumeration_of_reference_sheets
    {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {I:Type*}[Fintype I](C:I→Type*)[∀i,TopologicalSpace (C i)][∀i,MeasurableSpace (C i)]
    (ρ:I→ℝ)(b:∀i,ℝ×C i→OrbitSpace H.flow H.outside)(q:OrbitSpace H.flow H.outside)
    (compact:∀i,IsCompact {x:ℝ×C i|x.1∈Ioo 0 (ρ i) ∧ b i x=q})
    (localInv:∀i,∀x:ℝ×C i,x.1∈Ioo 0 (ρ i)→∃U:Set (ℝ×C i),IsOpen U ∧ x∈U ∧ InjOn (b i) (U∩{w|w.1∈Ioo 0 (ρ i)})):
    let X:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside;let π:=fun x:X=>H.actualOrbitProjection x.val
    let Y:=fun i=>ℝ×C i;let B:=fun i=>(↥{w:Y i|w.1∈Ioo 0 (ρ i) ∧ b i w=q})
    letI : Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    ∃ A:ActualSpatialMetricAtlas X,
      (∀p j x,x∈(A.chart p).source∩(A.chart j).source→0<(actualSpatialJacobian (A.transition p j) (A.chart p x)).det) ∧
      ∀(core:Set X)(V:Set Q),IsOpen V→q∈V→Disjoint (π '' core) V→
      ∃(e:OpenPartialHomeomorph Q SpaceModel)(f:SpaceModel→ℝ)(K:Set SpaceModel),
        q∈e.source ∧ ContDiff ℝ ∞ f ∧ IsCompact K ∧ K⊆e.target ∧
        (∀z∉K,f z=0) ∧ (∀z,0≤f z) ∧ 0<f (e q) ∧ (∫z,f z)=1 ∧
        let L:=e.symm '' K;let F:=actualOriginalProjectionLocalSignedScalar A π e f
        q∈L ∧ IsCompact (π ⁻¹' L) ∧
        ∀(O:I→Set X),Pairwise (fun i j=>Disjoint (O i) (O j))→(∀x∉core,∃i,x∈O i)→
        ∀(ν:∀i,Measure (Y i))(G:∀i,Y i→X), (∀i,Measurable (G i))→
        ∀(v:∀i,Y i→ℝ)(W:∀i,Y i→Y i)(g:∀i,B i→Y i→ℝ),
          (∀i j t,g i j t≠0→b i t∈L)→
          (∀i j s,g i j (W i s)≠0→G i s∈O i ∧ π (G i s)=b i (W i s))→
          (∀i j,(∫t,g i j t ∂ν i)=1)→
          (∀i j,let k:=fun t=>(1-v i t)*g i j (W i t)
            Integrable k (ν i) ∧ (∫t,k t ∂ν i)=∫t,g i j t ∂ν i)→
          (∀i,∀x∈O i,π x∈L→∃U:Set X,x∈U ∧ IsOpen U ∧ U⊆O i ∧
            ∀Z:Set X,MeasurableSet Z→Z⊆U→
              (∫z in Z,F z ∂A.volume)=∫t in (G i) ⁻¹' Z,(1-v i t)*(∑' j:B i,g i j (W i t)) ∂ν i)→
          ∃! w:(i:I)×Y i,w.2.1∈Ioo 0 (ρ w.1) ∧ b w.1 w.2=q:=by
  classical
  intro X Q π Y B
  letI : Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  letI :∀i,Finite (B i):=fun i=>(compact_genuine_local_inverse_fibre_is_finite
    {w:Y i|w.1∈Ioo 0 (ρ i)} (b i) q (compact i) (localInv i)).to_subtype
  letI :∀i,Fintype (B i):=fun i=>Fintype.ofFinite (B i)
  obtain ⟨A,sg,tests⟩:=the_same_R20_physical_section_owns_a_genuine_unit_target_test_and_compact_source_shelf_in_every_chosen_neighborhood_of_each_actual_orbit R
  refine ⟨A,sg,?_⟩
  intro core V vo qv away
  obtain ⟨e,f,K,here,fs,kc,kt,off,nn,pos,unit,qL,lc,lv,shelf,fo,fi,fm⟩:=tests q V vo qv
  refine ⟨e,f,K,here,fs,kc,kt,off,nn,pos,unit,?_⟩
  intro L F
  refine ⟨qL,shelf,?_⟩
  intro O disj trunc ν G gm v W g ref link mass warp read
  have only:Fintype.card (Sigma B)=1:=
    originalEnd_one_true_compact_test_outside_the_image_of_the_source_core_constructs_its_own_finite_source_chart_ledger_and_has_precisely_one_physical_reference_inverse_branch
      Y B π R.proper L lc O disj core (away.mono_right lv) trunc A.volume ν G gm F fi fo fm b v W g ref link mass warp
      (by simpa only [tsum_fintype] using read)
  obtain ⟨root,all⟩:=Fintype.card_eq_one_iff.mp only
  refine ⟨⟨root.1,root.2.val⟩,root.2.property,?_⟩
  rintro ⟨i,w⟩ hit
  let other:Sigma B:=⟨i,⟨w,hit⟩⟩
  exact congrArg (fun z:Sigma B=>(⟨z.1,z.2.val⟩:Sigma Y)) (all other)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.compact_genuine_local_inverse_fibre_is_finite
#print axioms EMClassification.C30RSeatEnds.the_genuine_degree_one_R20_section_counts_actual_positive_radius_preimages_of_one_deep_original_orbit_without_a_prior_enumeration_of_reference_sheets
