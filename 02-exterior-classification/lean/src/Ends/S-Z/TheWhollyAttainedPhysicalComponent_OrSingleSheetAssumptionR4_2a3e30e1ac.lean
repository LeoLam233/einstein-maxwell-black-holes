import C30RSeatEndsTheSameFullyMaterialComponentOfTheTrueDegreeOneSectionOwnsBothItsOriginalQuotientReferenceAndAGloballyOrderedLogFibreOnTheSameGenuineWedgeR6
import C30RSeatEndsBothEntireSignedPhysicalNullAxesOfTheSameMaterialComponentHaveTheActualOpenFourDimensionalInverseAndTheFlightOfItsOwnObserverNormalExponentialR4
import C30RSeatEndsTheTrueOrdinaryAxisAndTheActualDoubleCentreProduceOneInjectiveSignedComponentSourceWithItsOwnSelectedPhysicalClosedRecutAtUniformDepthR4
import C30RSeatEndsTheRealOriginalCountingPacketRetainsTheIdenticalMaterialRadiiHeightSourceAndReferenceForTheOrientedBranchSum

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The actual physical reference in the SAME observer axes, including
its boundary recut from the distinguished original section. The source
is injective in spacetime on the open shelf; nothing at this stage
asserts injectivity of its orbit projection, or of the angle after a
height-dependent stationary recut. -/
def OriginalAttainedMarkedPhysicalCountingSource
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:PhysicalReferenceForOneOriginalMark R c):Prop:=
  let X:=H.originalPhysicalSeparatedDoubleSurface; let C:=↥c.val
  let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
  ∃(d a:ℝ)(h:X→ℝ)(w:C→ℝ)(t u:ℝ×C→ℝ)(G:ℝ×C→M)(P:StationaryFlow C)
    (i:↥(Ioo (0:ℝ) d)×C→H.actualOutsideOpen),
    a∈Ioo 0 d ∧ D.a=d ∧ D.use=a ∧ D.P=P ∧ D.h=u ∧
    (∀m,0<h m) ∧ Continuous w ∧ (∀y,SameOriginalMaterialObserverLegReading H A h (φ y)) ∧
    (∀s y,φ (P.eval s y)=H.originalDoubleKillingLabel s (φ y)) ∧
    let phase:=originalCornerNormalPhase (fun m:X=>m.val.point)
      (fun m:X=>(A m).gaugedOutgoing (h m)) (fun m:X=>(A m).gaugedIncoming (h m))
    let J:=fun (r l:ℝ)(y:C)=>H.actualExpBase (phase (φ y) (r*Real.exp (l+w y)) (r*Real.exp (-(l+w y))))
    (∀z,(i z).val=J z.1.val 0 z.2) ∧
    (∀(r:↥(Ioo (0:ℝ) D.a))(ρ:↥(Ioo (0:ℝ) d)),r.val=ρ.val→∀y:C,D.b (r,y)=H.actualOrbitProjection (i (ρ,y))) ∧
    IsLocalHomeomorph (fun z=>H.actualOrbitProjection (i z)) ∧ ContinuousOn t (Ioo 0 a×ˢuniv) ∧
    ContinuousOn G (Ico 0 a×ˢuniv) ∧ (∀y:C,G (0,y)=y.val.val.point) ∧
    (∀z∈Ioo 0 a×ˢuniv,G z=J z.1 (t z) z.2 ∧ G z∈S₁ ∧ ∀l:ℝ,J z.1 l z.2∈closure S₁↔l=t z) ∧
    (∀(r:↥(Ioo (0:ℝ) d)),r.val<a→∀y:C,G (r.val,y)=H.flow.eval (u (r.val,y)) (i (r,P.eval (-(u (r.val,y))) y)).val) ∧
    (∀z:↥(Ioo (0:ℝ) D.a)×C,z.1.val<a→(D.g z).val=G (z.1.val,z.2)) ∧
    (Ioo 0 a×ˢ(univ:Set C)).InjOn G ∧
    ∀(y:C)(V:Set C),V∈𝓝 y→∀v>0,∀ᶠ k:ActualS1OriginalLabel H in 𝓝 y.val.val,
      ∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<v ∧ ∃m∈V,G (r,m)=p.val

/-- For a wholly attained component of the same marked edge, pay the
angle body, both physical null legs, the actual zero-time branch, the
closed injective material recut and the full angularly-local marked
source in a single application. Compact escape and local properness
are fields of this very D, not paid by independently selecting a
different proper topological model. -/
theorem the_original_wholly_attained_component_yields_a_single_counting_packet_whose_reference_and_injective_closed_recut_are_the_same_two_normal_physical_exponential_with_all_true_selected_side_labels
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      H.IntrinsicMixedFiniteSectionMark E k ∧ IsOpen U ∧ IsOpenEmbedding b ∧
      (∀y:E,y.val.point∈H.HplusClosed∩H.HminusClosed→y∈U) ∧
      (∀s y,P s y∈U↔y∈U) ∧
      (∀y:U,∀o:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 o.val↔o=b y) ∧
      ∀c:edgeComponents R.sectionSet,c.val⊆U→
        ∃φ:↥c.val→X,IsOpenEmbedding φ ∧ IsCompact (range φ) ∧ IsConnected (range φ) ∧
          (∀y:↥c.val,∀o:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 o.val↔o=φ y) ∧
          (∀y:↥c.val,y.val.val.point∈H.HplusClosed∩H.HminusClosed→(φ y).val=y.val.val) ∧
          ∀A:(m:X)→H.ActualDoubleAxisMark m.val,
            ∃D:PhysicalReferenceForOneOriginalMark R c,OriginalAttainedMarkedPhysicalCountingSource R c φ A D:=by
  classical
  intro E X
  obtain ⟨P,k,U,b,mark,uo,ub,double,pu,own,assign⟩:=
    every_fully_attained_component_of_the_same_degree_one_section_is_one_genuine_open_compact_connected_material_body_in_the_actual_stationary_bifurcation_surface R
  refine ⟨P,k,U,b,mark,uo,ub,double,pu,own,?_⟩
  intro c cu
  obtain ⟨φ,emb,op,kc,kn,ori,diag,_,inv⟩:=assign c cu
  refine ⟨φ,emb,kc,kn,ori,diag,?_⟩
  intro A
  let C:=↥c.val
  let K:TopologicalSpace.Opens X:=⟨range φ,op⟩
  let e:C≃ₜ↥K:=emb.isEmbedding.toHomeomorph
  let I:=𝓘(ℝ,ℝ×ℝ)
  obtain ⟨ch,man,h,w,hp,read,ws,_,E₀,τ,δ,dp,_,_,ts,fwd,back,_,limit,⟨d,dd,bound,native⟩,flight,ordered⟩:=
    the_same_compact_material_body_supplies_its_original_reference_fibre_the_actual_marked_axes_and_the_full_strictly_ordered_normal_logarithm H x xR K kc kn inv A
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  letI :IsManifold I ∞ X:=man
  letI :LocallyPathConnectedSpace X:=ChartedSpace.locallyPathConnectedSpace (H:=ℝ×ℝ) X
  letI :LocallyPathConnectedSpace C:=emb.locallyPathConnectedSpace
  let PC:=fun (s:ℝ)(m:↥K)=>(⟨H.originalDoubleKillingLabel s m.val,inv s m.val m.property⟩:↥K)
  let q:=fun m:X=>m.val.point
  let k₀:=fun m:X=>(A m).gaugedOutgoing (h m)
  let n₀:=fun m:X=>(A m).gaugedIncoming (h m)
  let phase:=originalCornerNormalPhase q k₀ n₀
  let FK:=fun z:ℝ×ℝ×↥K=>H.actualExpBase (phase z.2.2.val z.1 z.2.1)
  let J:=fun (r l:ℝ)(m:↥K)=>FK (r*Real.exp (l+w m),r*Real.exp (-(l+w m)),m)
  let B:=fun (s:ℝ)(m:↥K)=>Real.log (2*H.g (q (H.originalDoubleKillingLabel s m.val)) (H.framePush s (q m.val) (k₀ m.val)) (n₀ (H.originalDoubleKillingLabel s m.val)))+w m-w (PC s m)
  let ren:(ℝ×ℝ×C)≃ₜ(ℝ×ℝ×↥K):=(Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr e)
  have axes:=the_actual_ordered_logarithmic_room_of_the_same_physical_component_carries_its_true_four_dimensional_inverse_and_open_geodesic_flights_along_the_entire_finite_signed_axes H K kc inv A h hp read w ws.continuous E₀ τ fwd (fun l m=>congrArg Prod.fst (back l m)) limit
  have axes'(u v:ℝ)(zero:u*v=0)(y:C):MaterialRoomAt (FK∘ren) (u,v,y):=by
    obtain ⟨G,inside,germ⟩:=(axes u v zero (e y)).1
    refine ⟨ren.toOpenPartialHomeomorph.trans G,⟨mem_univ _,inside⟩,?_⟩
    exact germ.comp_tendsto (ren.continuous.tendsto _)
  have orig(y:C):H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 (φ y).val:=(ori y (φ y)).mpr rfl
  have rd(y:C):SameOriginalMaterialObserverLegReading H A h (φ y):=read (φ y) (mem_range_self y)
  have wc:Continuous (w∘e):=ws.continuous.comp e.continuous
  have doc(r:ℝ)(hr:r∈Ioo 0 d)(s:ℝ)(y:C):J r s (e y)∈H.outside:=(flight r ⟨hr.1,hr.2.trans_le bound⟩ s (e y)).2.1
  have ord(r:ℝ)(hr:r∈Ioo 0 d)(a b:ℝ)(ab:a<b)(y:C):Chronological H.g H.timeDirection (J r a (e y)) (J r b (e y)):=ordered r ⟨hr.1,hr.2.trans_le bound⟩ a b ab (e y)
  obtain ⟨a,ar,t,G,tc,gc,rim,graph,uni,inj,allLabels⟩:=
    an_actual_material_component_with_its_original_normal_exponential_and_ordered_fibre_produces_its_globally_injective_closed_section_source_at_some_uniform_depth_with_all_original_side_labels R mark c φ emb.continuous orig diag A h hp rd (w∘e) wc d dd doc ord axes'
  obtain ⟨joint,pz,pg,_⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have r0(m:↥K):PC 0 m=m:=Subtype.ext (pz m.val)
  have rs(s v:ℝ)(m:↥K):PC (s+v) m=PC s (PC v m):=Subtype.ext (pg v s m.val)
  have rpc:Continuous (fun z:ℝ×↥K=>PC z.1 z.2):=(joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let act:StationaryFlow C:={eval:=fun s y=>e.symm (PC s (e y))
                             zero:=fun y=>by rw [r0,e.symm_apply_apply]
                             add:=fun s v y=>by rw [rs,e.apply_symm_apply]}
  have ac:Continuous (fun z:ℝ×C=>act.eval z.1 z.2):=e.symm.continuous.comp (rpc.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  have ea(s:ℝ)(y:C):e (act.eval s y)=PC s (e y):=e.apply_symm_apply _
  have equiv(s:ℝ)(y:C):φ (act.eval s y)=H.originalDoubleKillingLabel s (φ y):=congrArg Subtype.val (ea s y)
  let u:=fun z:ℝ×C=>τ (t z,e z.2)
  have times(r:ℝ)(rr:r∈Ioo 0 a):Continuous (fun y:C=>u (r,y)):=ts.continuous.comp ((tc.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨rr,mem_univ _⟩)).prodMk e.continuous)
  obtain ⟨j,jr,jloc,_,_,_,_⟩:=native
  let re:(↥(Ioo (0:ℝ) d)×C)≃ₜ(↥(Ioo (0:ℝ) d)×↥K):=(Homeomorph.refl _).prodCongr e
  let i:=fun z:↥(Ioo (0:ℝ) d)×C=>j (re z)
  have ip:IsLocalHomeomorph (fun z=>H.actualOrbitProjection (i z)):=jloc.comp re.isLocalHomeomorph
  have iz(z:↥(Ioo (0:ℝ) d)×C):(i z).val=J z.1.val 0 (e z.2):=by
    change (j (re z)).val=H.actualExpBase (phase (e z.2).val
      (z.1.val*Real.exp (0+w (e z.2))) (z.1.val*Real.exp (-(0+w (e z.2)))))
    rw [zero_add]
    exact jr (re z)
  have motion(r:↥(Ioo (0:ℝ) d))(ra:r.val<a)(y:C):G (r.val,y)=H.flow.eval (u (r.val,y)) (i (r,act.eval (-(u (r.val,y))) y)).val:=by
    let l:=t (r.val,y);let s:=u (r.val,y);let m:=PC (-s) (e y)
    have hit:E₀ (s,m)=(l,e y):=by change E₀ (τ (l,e y),PC (-τ (l,e y)) (e y))=(l,e y);rw [←back,E₀.apply_symm_apply]
    have eq:(B s m,PC s m)=(l,e y):=(fwd s m).symm.trans hit
    have push:J r.val (0+B s m) (PC s m)=H.flow.eval s (J r.val 0 m):=(flight r.val ⟨r.property.1,r.property.2.trans_le bound⟩ 0 m).2.2 s
    rw [zero_add,show B s m=l from congrArg Prod.fst eq,show PC s m=e y from congrArg Prod.snd eq] at push
    rw [iz,ea]
    exact (graph (r.val,y) ⟨⟨r.property.1,ra⟩,mem_univ _⟩).1.trans push
  have cv(y:C)(v:ℝ)(vp:0<v):∀ᶠ k:ActualS1OriginalLabel H in 𝓝 y.val.val,∀p:H.outside,k.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<v ∧ ∃z:C,G (r,z)=p.val:=by
    filter_upwards [allLabels y univ (univ_mem) v vp] with m hit
    intro p same cut
    obtain ⟨r,rr,rv,z,_,eq⟩:=hit p same cut
    exact ⟨r,rr,rv,z,eq⟩
  obtain ⟨D,ad,us,ap,ah,bread,gread⟩:=
    the_actual_material_reference_and_the_same_closed_recut_produce_one_original_counting_packet_with_the_exact_original_radius_height_source_and_stationary_projection R c d a ar.1 ar.2.le act ac u times i ip G gc rim (fun r ra y=>⟨(graph (r.val,y) ⟨⟨r.property.1,ra⟩,mem_univ _⟩).2,motion r ra y⟩) cv
  exact ⟨D,d,a,h,w∘e,t,u,G,act,i,ar,ad,us,ap,ah,hp,wc,rd,equiv,iz,bread,ip,tc,gc,rim,fun z hz=>⟨(graph z hz).1,(graph z hz).2,uni z hz⟩,motion,gread,inj,allLabels⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_wholly_attained_component_yields_a_single_counting_packet_whose_reference_and_injective_closed_recut_are_the_same_two_normal_physical_exponential_with_all_true_selected_side_labels
