import C30RSeatEndsTrueNativeReferenceSheets
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def actualSourceBranchFibre {H:ClassificationInput (M:=M) (S:=S)} {R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)
    (r:ℝ)(q:OrbitSpace H.flow H.outside):Type _ :=
  {x:↥(Ioo (0:ℝ) D.a)×↥c.val // x.1.val<r ∧ D.b x=q}

private theorem exactBranchTransport {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet}(D:PhysicalReferenceForOneOriginalMark R c)
    (r:↥(Ioo (0:ℝ) D.a))(small:r.val<D.use)(q:OrbitSpace H.flow H.outside)
    (V K:Set (OrbitSpace H.flow H.outside))(vo:IsOpen V)(vq:q∈V)(vk:V⊆K)(kc:IsCompact K)(rim:∀y,D.b (r,y)∉K):
    Finite (actualSourceBranchFibre D r.val q) ∧
      ∀ᶠ u in 𝓝 q,Nonempty (actualSourceBranchFibre D r.val q ≃ actualSourceBranchFibre D r.val u):=by
  classical
  let X:=↥(Ioo (0:ℝ) D.a)×↥c.val
  let T:=actualSourceBranchFibre D r.val q
  obtain ⟨finite,W,wo,wq,_,B,U,apart,rooms,all⟩:=
    all_inverse_points_of_a_native_original_reference_over_a_deep_orbit_are_finite_and_its_only_sheets_over_one_common_neighbourhood D r small q V K vo vq vk kc rim
  refine ⟨finite.to_subtype,?_⟩
  filter_upwards [wo.mem_nhds wq] with u hu
  have recv(p:T):(B p).symm u∈U p:=(rooms p).2.2.2.2.2.2.1 hu
  have image(p:T):D.b ((B p).symm u)=u:=((rooms p).2.2.2.2.1 (recv p)).trans ((B p).right_inv ((rooms p).2.2.2.2.2.1 hu))
  let f:T→actualSourceBranchFibre D r.val u:=fun p=>⟨(B p).symm u,(rooms p).2.2.2.1 (recv p),image p⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro p k same
    by_contra diff
    have eq:(B p).symm u=(B k).symm u:=congrArg Subtype.val same
    exact (Set.disjoint_left.mp (apart diff)) (recv p) (eq.symm ▸ recv k)
  · intro x
    have inside:x.val∈⋃p:T,U p:=all ▸ (show x.val.1.val<r.val ∧ D.b x.val∈W from ⟨x.property.1,x.property.2.symm ▸ hu⟩)
    obtain ⟨p,member⟩:=Set.mem_iUnion.mp inside
    refine ⟨p,Subtype.ext ?_⟩
    exact (rooms p).2.2.2.2.2.2.2.2.1 (recv p) member ((image p).trans x.property.2.symm)

/-- On the actual R20 orbit space remove one compact remainder (including
ALL of the chosen positive rims). At every remaining orbit off the actual
AF sheet, the disjoint sum of original zero-time reference inverses is
nonempty, finite, and locally unchanged as a genuine fibre. No angular
diffeomorphism is assumed of the recut, and inverses from different
physical components are counted separately. -/
theorem actual_degree_section_with_mixed_packets_only_has_a_finite_nonempty_locally_constant_total_of_genuine_reference_branches_at_every_deep_original_orbit
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (onto:Surjective (fun x:R.sectionSet=>H.actualOrbitProjection x.val))
    (mixed:∀c:edgeComponents R.sectionSet,(∃l∈c.val,l.val.point∈H.HplusClosed∩H.HminusClosed)→Nonempty (PhysicalReferenceForOneOriginalMark R c)):
    ∃A:∀c:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R c,
      ∀r:∀c,↥(Ioo (0:ℝ) (A c).a),(∀c,(r c).val<(A c).use)→
        let Q:=OrbitSpace H.flow H.outside;let π:=H.actualOrbitProjection
        let remote:=(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
        let T:=fun q:Q=>(c:edgeComponents R.sectionSet)×actualSourceBranchFibre (A c) (r c).val q
        ∃K:Set Q,IsCompact K ∧ (∀c y,(A c).b (r c,y)∈K) ∧
          ∀q:Q,q∉K→(Finite (T q) ∧ (∀ᶠ u in 𝓝 q,Nonempty (T q ≃ T u)) ∧
            (q∉π '' remote→Nonempty (T q))):=by
  classical
  let E:=edgeComponents R.sectionSet
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI :Finite E:=parts.1.to_subtype
  letI :T2Space (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitT2
  letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI :LocallyCompactSpace (OrbitSpace H.flow H.outside):=ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  obtain ⟨A,core⟩:=mixed_reference_packets_only_on_components_that_actually_meet_the_two_horizons_complete_the_whole_original_degree_section_roster_and_its_real_compact_counting_core R mixed
  refine ⟨A,?_⟩
  intro r sm Q π remote T
  let rim:E→Set Q:=fun c=>range (fun y:↥c.val=>(A c).b (r c,y))
  have compact(c:E):IsCompact (rim c):=by
    obtain ⟨l,cl⟩:=c.property
    letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cl ▸ (parts.2.1 l).2.1)
    exact isCompact_range ((A c).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨K,kc,contains,_,exhaust⟩:=core (fun c=>(r c).val) (fun c=>(r c).property.1) (⋃c:E,rim c) (isCompact_iUnion compact)
  have allrim(c:E)(y:↥c.val):(A c).b (r c,y)∈K:=contains (mem_iUnion.mpr ⟨c,mem_range_self y⟩)
  refine ⟨K,kc,allrim,?_⟩
  intro q off
  obtain ⟨J,jc,jn⟩:=exists_compact_mem_nhds q
  obtain ⟨L,ln,lc,lin⟩:=exists_mem_nhds_isClosed_subset (kc.isClosed.isOpen_compl.mem_nhds off)
  let B:=J∩L
  have bn:B∈𝓝 q:=inter_mem jn ln
  have bc:IsCompact B:=jc.inter_right lc
  have one(c:E):Finite (actualSourceBranchFibre (A c) (r c).val q) ∧ ∀ᶠ u in 𝓝 q,
      Nonempty (actualSourceBranchFibre (A c) (r c).val q ≃ actualSourceBranchFibre (A c) (r c).val u):=
    exactBranchTransport (A c) (r c) (sm c) q (interior B) B isOpen_interior (mem_interior_iff_mem_nhds.mpr bn) interior_subset bc
      (fun y h=>(lin h.2) (allrim c y))
  letI (c:E):Finite (actualSourceBranchFibre (A c) (r c).val q):=(one c).1
  refine ⟨inferInstance,?_,?_⟩
  · filter_upwards [Filter.eventually_all.mpr (fun c=>(one c).2)] with u equiv
    exact ⟨Equiv.sigmaCongrRight (fun c=>Classical.choice (equiv c))⟩
  · intro far
    obtain ⟨p,eq⟩:=onto q
    change H.actualOrbitProjection p.val=q at eq
    have missed:H.actualOrbitProjection p.val∉K:=fun h=>off (eq ▸ h)
    rcases exhaust p.val p.property missed with old|⟨c,z,⟨zr,zu⟩,zp⟩
    · exact (far ⟨p.val,old,eq⟩).elim
    · refine ⟨⟨c,⟨(z.1,(A c).P.eval (-((A c).h (z.1.val,z.2))) z.2),zr,?_⟩⟩⟩
      exact ((A c).present z zu).2.symm.trans ((congrArg H.actualOrbitProjection zp).trans eq)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_degree_section_with_mixed_packets_only_has_a_finite_nonempty_locally_constant_total_of_genuine_reference_branches_at_every_deep_original_orbit
