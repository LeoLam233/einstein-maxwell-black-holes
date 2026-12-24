import C30RTod5TheSameLatePhysicalEndClockPacketsGiveOneRealCompactTruncationBookAndItsMatchedOriginalStationaryProductR3

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance 
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}

/-- Match the time only after all physical zero sections have been
selected. All true deep events on those sections are preserved when
the original harmonic AF clock is joined on the whole exterior. -/
theorem c30rTod5_matching_the_whole_time_to_its_fixed_actual_physical_end_packets_keeps_every_one_of_their_deep_written_events_exactly_at_global_time_zero
    {I:Type*}[Finite I] {Y:I→Type*}[∀ i,TopologicalSpace (Y i)][∀ i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
    (r:ℝ)(r0:H.R<r)
    (outer:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))
    (ot:outer.target=Ioi (Real.log r)×ˢ(univ:Set ActualEndUnitSphere))
    (os:(C.room none:Set (OrbitSpace H.flow H.outside))=outer.source)
    (rsource:outer.source=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖})
    (od:C.depth none=fun q=>(outer q).1)
    (start:Real.log r<C.start none)
    (rad:∀u:H.FarLabel,r<‖u.val‖→(outer (H.actualTailQuotient u)).1=Real.log ‖u.val‖)
    (U:∀ i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) C (some i))
    (write:∀i:I,ℝ→Y i→M)
    (event:∀i s,s>(U i).cut→∀y,∃h:write i s y∈H.outside,
      (U i).chart.symm (s,y)=H.actualOrbitProjection ⟨write i s y,h⟩ ∧ (U i).time.t (write i s y)=0)
    (v:SpaceModel)(vR:H.R<‖v‖):
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (A:ActualGraphNativeLogClockCollars Q (Option I))
      (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
      (k:OpenPartialHomeomorph Q SpaceModel)(B:ℝ)(N:RestActualOriginalPhysicalEndReceipt H τ)(t:M→ℝ),
      0<B ∧ eAF.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere) ∧
      (A.room none:Set Q)=eAF.source ∧ A.depth none=(fun q=>(eAF q).1) ∧
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ eAF eAF.source ∧
      ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ eAF.symm eAF.target ∧
      (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
      (∀i:I,(A.room (some i):Set Q)=(U i).chart.source ∧
        A.start (some i)=(U i).cut ∧ A.depth (some i)=fun q=>((U i).chart q).1) ∧
      ContMDiffOn STModel RModel ∞ t H.outside ∧
      (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel t p w)) ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(t p.val,H.actualOrbitProjection p)) ∧
      N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
      N.twist=adm.twist ∧ (∀z,N.A.inverseChart z=adm.A.inverseChart z) ∧
      ∃a:Option I→ℝ, (∀j,A.start j≤a j) ∧
      (∀p,H.actualOrbitProjection p∈A.above none (a none)→t=ᶠ[𝓝 p.val]c30rTod5OriginalADMAffineClock adm) ∧
      (∀ i p,H.actualOrbitProjection p∈A.above (some i) (a (some i))→t=ᶠ[𝓝 p.val](U i).time.t) ∧
      ∀i s,s>a (some i)→∀y,t (write i s y)=0 := by
  classical
  intro Q
  obtain ⟨A,eAF,k,B,N,T,Bp,tar,Ar,Ad,As,Ai,AF,retain,Smooth,Time,product,sa,sm,se,sb,sw,sv,a,al,far,inner⟩:=
    c30rTod5_the_same_exact_normalized_inner_packets_and_actual_far_chart_make_one_compact_cut_and_one_whole_original_temporal_product
      adm C r r0 outer ot os rsource od start rad U v vR
  refine ⟨A,eAF,k,B,N,T,Bp,tar,Ar,Ad,As,Ai,AF,retain,Smooth,Time,product,sa,sm,se,sb,sw,sv,a,al,far,inner,?_⟩
  intro i s hs y
  have earlier:(U i).cut<s:=((retain i).2.1.symm.trans_le (al (some i))).trans_lt hs
  obtain ⟨hp,hq,zero⟩:=event i s earlier y
  let q:H.actualOutsideOpen:=⟨write i s y,hp⟩
  have sMem:(s,y)∈(U i).chart.target:=by
    rw [(U i).target]
    exact ⟨(U i).deep.trans earlier,mem_univ _⟩
  have inRoom:H.actualOrbitProjection q∈A.above (some i) (a (some i)):=by
    change H.actualOrbitProjection q∈(A.room (some i):Set Q) ∧ a (some i)<A.depth (some i) (H.actualOrbitProjection q)
    rw [(retain i).1,(retain i).2.2,←hq]
    refine ⟨(U i).chart.map_target sMem,?_⟩
    change a (some i)<((U i).chart ((U i).chart.symm (s,y))).1
    rw [(U i).chart.right_inv sMem]
    exact hs
  exact (inner i q inRoom).eq_of_nhds.trans zero

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_matching_the_whole_time_to_its_fixed_actual_physical_end_packets_keeps_every_one_of_their_deep_written_events_exactly_at_global_time_zero
