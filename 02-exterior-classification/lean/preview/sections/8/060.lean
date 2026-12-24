import C30RSeatEndsTheWhollyAttainedCompactPhysicalReferenceRetainsItsOwnPositiveAngularMetricAmbientInverseReaderAndAllTimeOrderedTwoSidedNormalClockR4
import C30RSeatEndsTheLiteralOpenOriginOfAWhollyReachedCountedComponentPullsBackItsSamePositiveMetricAndActualStationaryIsometryAcrossTheUnchangedLabelMapR2
import C30RSeatEndsTheGenuinePhysicalOriginImmersionOfAWhollyAttainedMarkedBranchOwnsItsNativePositiveAreaAndTheSameStationaryReparametrizedIntegralR2
import C30RSeatEndsTheOpenSetOfAllRealizedCornerOriginsOfAWholeComponentKeepsTheActualFourDimensionalExponentialSmoothlyInvertibleNearItsFullAngularZeroSection
import C30RSeatEndsTheActualTimeOrderedLogarithmOfAFullyReachedComponentTransportsItsRegularTwoAxisExponentialIntoTheOriginalPhysicalTimeZeroChartAtEveryPositiveSmallRadiusR3
import C30RSeatEndsThePositiveDerivativeOfTheFixedReceivingAngleClockOnAWhollyReachedComponentKeepsItsOwnActualOldTimeColumnFutureTimelikeAtEveryZeroTimeEvent
import C30RSeatEndsTheGenuinelyOrderedNormalMaterialLogarithmAtItsFixedActualAngleHasASmoothTwoSidedChangeOfTimeWithStrictlyPositiveDerivativeWithoutAPeriodicReturnR3
import C30RSeatEndsTheActualSignedDegreeSectionPaysAllPositiveMaterialPricesOnEveryPartiallyReachedInnerComponentFromItsOwnRegisteredPhysicalLogarithmR2
import C30RSeatEndsTheWhollyAttainedPhysicalComponentProducesOneIdenticalMarkedReferenceAndItsEntireInjectiveOldSectionSourceBeforeAnyAngularPeriodOrSingleSheetAssumptionR4
import C30RSeatEndsOnlyTheGenuinelyPartlyMissingComponentsRemainToCompleteTheOneActualReferenceRosterAndItsSameCompactCountingCore
import C30RSeatEndsEveryPartlyMissingComponentOfTheActualOriginalProperDegreeSectionHasOneUniformPositiveWidthAndAUniqueContinuousMaterialHeightOverItsEntireTrueAngularBodyExhaustingAllSeparatedCutLabelsR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Construct the physical observer, section graph, zero-time projection, positive
area, actual full-dimensional regular clock and its conormal using a single
choice throughout.  The finite-time angular recut is not assumed invertible. -/
theorem every_fully_attained_component_of_the_one_original_R20_origin_atlas_produces_its_own_registered_material_reference_and_full_positive_degree_prices
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(dyn:NativeMixedLabelDynamics R P k U b)
 (read:∀x:U,∀o:H.originalPhysicalSeparatedDoubleSurface,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 o.val↔o=b x)
 (act:∀u:U,∀s,∀z:U,z.val=P s u.val→b z=H.originalDoubleKillingLabel s (b u))
 (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (c:edgeComponents R.sectionSet)(contained:c.val⊆U):
 ∃D:PhysicalReferenceForOneOriginalMark R c,OriginalAttainedMarkedPhysicalCountingSource R c (fun y:↥c.val=>b ⟨y.val,contained y.property⟩) A D ∧
  ∃v>0,v≤D.use ∧ ∀r:↥(Ioo (0:ℝ) D.a),r.val<v→actualPositiveMaterialPricesForTheNormalizedSection R D r:=by
  classical
  let E:=edgeOf R.sectionSet
  let X:=H.originalPhysicalSeparatedDoubleSurface
  have eb:IsOpenEmbedding b:=IsOpenEmbedding.of_continuous_injective_isOpenMap dyn.continuousOrigin dyn.originInjective dyn.originOpen
  have pc:=dyn.motion
  have p0:=dyn.zero
  obtain ⟨l,cl⟩:=c.property
  obtain ⟨oc,cc,cn⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l
  have cO:IsClopen c.val:=cl ▸ oc
  have cK:IsCompact c.val:=cl ▸ cc
  have cC:IsConnected c.val:=cl ▸ cn.1
  letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp cK
  letI :ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp cC
  let i:=fun x:↥c.val=>(⟨x.val,contained x.property⟩:U)
  have ic:Continuous i:=continuous_subtype_val.subtype_mk _
  have io:IsOpenMap i:=by
    intro V vO
    have same:i '' V=(Subtype.val:U→E) ⁻¹' ((Subtype.val:↥c.val→E) '' V):=by
      ext y;constructor
      · rintro ⟨x,h,rfl⟩;exact ⟨x,h,rfl⟩
      · rintro ⟨x,h,hv⟩;exact ⟨x,h,Subtype.ext hv⟩
    rw [same];exact (cO.isOpen.isOpenMap_subtype_val V vO).preimage continuous_subtype_val
  have ie:IsOpenEmbedding i:=IsOpenEmbedding.of_continuous_injective_isOpenMap ic (fun _ _ e=>Subtype.ext (congrArg (Subtype.val:U→E) e)) io
  let j:=b∘i
  have op:IsOpenEmbedding j:=eb.comp ie
  have keeps(t:ℝ)(x:↥c.val):P t x.val∈c.val:=by
    let f:=fun r:ℝ=>P r x.val
    have fc:Continuous f:=pc.comp (continuous_id.prodMk continuous_const)
    have mem:x.val∈range f:=⟨0,p0 x.val⟩
    have tube:range f⊆connectedComponent x.val:=(isPreconnected_range fc).subset_connectedComponent mem
    exact cO.connectedComponent_subset x.property (tube ⟨t,rfl⟩)
  have equivariant(t:ℝ)(x:↥c.val):∃z:↥c.val,z.val=P t x.val ∧ j z=H.originalDoubleKillingLabel t (j x):=by
    let z:↥c.val:=⟨_,keeps t x⟩
    exact ⟨z,rfl,act (i x) t (i z) rfl⟩
  have mark:=dyn.mark
  let φ:=j
  have emb:IsOpenEmbedding φ:=op
  have OP:IsOpen (range φ):=emb.isOpen_range
  have kc:IsCompact (range φ):=isCompact_range emb.continuous
  have kn:IsConnected (range φ):=isConnected_range emb.continuous
  have ori(y:↥c.val):∀o:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 o.val↔o=φ y:=read (i y)
  have diag(y:↥c.val)(db:y.val.val.point∈H.HplusClosed∩H.HminusClosed):(φ y).val=y.val.val:=by
    let z:=i y
    obtain ⟨A',atA⟩:=(dyn.mark z.val).2.2.1 db
    let m:X:=⟨z.val.val,db⟩
    have rel:H.OriginalSignedCutRayOrigin (k z.val).1 (k z.val).2 m.val:=by
      rw [(dyn.mark z.val).2.1.mpr db.1,atA]
      exact ⟨db,A',H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.refl _⟩
    exact congrArg Subtype.val ((read z m).mp rel).symm
  have inv:∀s y,y∈range φ→H.originalDoubleKillingLabel s y∈range φ:=by
    rintro s _ ⟨y,rfl⟩
    obtain ⟨v,_,ev⟩:=equivariant s y
    exact ⟨v,ev⟩
  let C:=↥c.val
  let K:TopologicalSpace.Opens X:=⟨range φ,OP⟩
  let e:C≃ₜ↥K:=emb.isEmbedding.toHomeomorph
  let I:=𝓘(ℝ,ℝ×ℝ)
  obtain ⟨ch,man,qs,written,positive,_,h,w,hp,read,ws,ps,E₀,τ,δ,dp,es,bs,ts,fwd,back,_,limit,start,nativeFuture,⟨d,dd,bound,native⟩,flight,ordered⟩:=
    the_same_compact_wholly_attained_physical_corner_body_keeps_its_actual_smooth_angular_readers_positive_area_and_original_ordered_normal_reference_in_the_identical_material_gauge H x xR K kc kn inv A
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
  refine ⟨D,⟨d,a,h,w∘e,t,u,G,act,i,ar,ad,us,ap,ah,hp,wc,rd,equiv,iz,bread,ip,tc,gc,rim,fun z hz=>⟨(graph z hz).1,(graph z hz).2,uni z hz⟩,motion,gread,inj,allLabels⟩,?_⟩

  obtain ⟨chC,mm,fe,be,qsm,qpos⟩:=
    the_exact_material_tag_into_an_open_original_angle_surface_preserves_the_positive_induced_physical_metric_in_its_own_transported_coordinates H K e q qs positive
  letI:ChartedSpace (ℝ×ℝ) C:=chC
  letI:IsManifold I ∞ C:=mm
  letI:MeasurableSpace C:=borel C
  letI:BorelSpace C:=⟨rfl⟩
  let Q:=fun y:C=>q (e y).val
  have Aflow:ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>act.eval z.1 z.2):=
    be.comp (ps.comp (contMDiff_fst.prodMk (fe.comp contMDiff_snd)))
  have Qm(s:ℝ)(y:C):Q (act.eval s y)=H.flow.eval s (Q y):=
    congrArg (fun m:X=>m.val.point) (equiv s y)
  obtain ⟨α,μ,finite,area,_,density,fw,bw,iso,_,cnt⟩:=
    the_actual_positive_compact_origin_screen_of_the_same_counted_material_component_pays_its_stationary_angle_area_and_signed_chart_mass R c act Q qsm qpos Aflow Qm
  let ξ:=fun (s:ℝ)(m:↥K)=>B s (PC (-s) m)
  obtain ⟨V,vf,_,vs,vi,rate⟩:=the_ordered_stationary_normal_reference_has_a_smooth_original_fixed_angle_time_reparametrization_with_strictly_positive_derivative_everywhere PC r0 rs ps B τ E₀ es bs fwd back
    (fun m l v hv=>sub_nonneg.mp (limit.choose_spec.2 l v m hv).1)
  let F₂:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (phase z.2.val z.1.1 z.1.2)
  let raw:=fun (r:ℝ)(y:C)(l:ℝ)=>F₂ ((r*Real.exp l,r*Real.exp (-l)),e y)
  let cur:=fun z:ℝ×ℝ×C=>H.flow.eval z.2.1 (J z.1 0 (PC (-z.2.1) (e z.2.2)))
  have undo(s:ℝ)(m:↥K):PC s (PC (-s) m)=m:=by rw [←rs,add_neg_cancel,r0]
  have compare(r:ℝ)(hr:r∈Ioo 0 δ)(s:ℝ)(y:C):cur (r,s,y)=raw r y (ξ s (e y)+w (e y)):=by
    let m:=PC (-s) (e y)
    have eq:(J r (0+B s m) (PC s m))=H.flow.eval s (J r 0 m):=(flight r hr 0 m).2.2 s
    have backA:PC s m=e y:=undo s (e y)
    rw [zero_add,backA] at eq
    exact eq.symm
  have zeroξ(m:↥K):ξ 0 m=0:=by
    have sub:B 0 m=0:=congrArg Prod.fst ((fwd 0 m).symm.trans (start m))
    change B 0 (PC (-0) m)=0
    simpa only [neg_zero,r0] using sub
  have regular:=the_whole_original_open_set_of_actually_attained_physical_origins_keeps_the_two_normal_exponential_with_its_own_smooth_inverse_near_its_actual_angular_zero_section H K A h written read
  have germ:=the_same_regular_material_two_axis_exponential_over_the_wholly_reached_origin_body_and_its_ordered_normal_clock_give_the_actual_time_zero_spacetime_inverse e fe be V vs vi ξ vf w ws F₂ cur regular δ dp compare
  have live:=the_genuine_increasing_stationary_time_of_a_wholly_attained_original_corner_body_preserves_the_true_future_normal_at_its_unchanged_zero_time_reference H cur raw (fun s y=>ξ s (e y)) (fun y=>w (e y)) δ compare (fun y=>zeroξ (e y)) (fun y=>rate 0 (e y)) (fun r hr y=>nativeFuture r hr (e y))
  have cov(r s:ℝ)(v:ℝ×C):cur (r,v.1+s,act.eval s v.2)=H.flow.eval s (cur (r,v)):=by
    change H.flow.eval (v.1+s) (J r 0 (PC (-(v.1+s)) (e (act.eval s v.2))))=H.flow.eval s (H.flow.eval v.1 (J r 0 (PC (-v.1) (e v.2))))
    rw [ea,←rs,show -(v.1+s)+s= -v.1 by ring]
    rw [add_comm v.1 s]
    exact H.flow.add s v.1 _
  have inside(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→let line:=fun t:ℝ=>cur (z.1,t,z.2)
      FutureTimelike H.g H.timeDirection (line 0) (velocity line 0):=by
    filter_upwards [(continuous_fst.tendsto (0,y)).eventually (Iio_mem_nhds dp)] with z hz
    exact fun rp=>live z.1 ⟨rp,hz⟩ z.2
  obtain ⟨v,pv,va,strip⟩:=the_original_regular_zero_time_tube_with_its_actual_timelike_rays_and_one_future_material_mark_has_the_original_future_conormal_orientation_everywhere_in_its_entire_stationary_strip H act Aflow cur a ar.1 (fun r _ s z=>cov r s z) isPreconnected_univ
    (⟨l,cl ▸ mem_connectedComponent⟩:C) germ (fun y=>(inside y).mono (fun _ hz rpos=>(hz rpos).1)) (inside _)
  have ua:v≤D.use:=us.symm ▸ va
  have continuousU:ContinuousOn u (Ioo 0 a×ˢ(univ:Set C)):=ts.continuous.comp_continuousOn (tc.prodMk ((e.continuous.comp continuous_snd).continuousOn))
  refine ⟨v,pv,ua,?_⟩
  apply the_one_true_mixed_logarithmic_tube_with_its_own_native_time_column_and_continuous_marked_section_pays_the_entire_normalized_stokes_test_on_each_smaller_original_strip R D chC v ua cur α μ mm fw bw finite area density (ap.symm ▸ iso) (ap.symm ▸ cnt) (ap.symm ▸ Aflow)
  · rw [ah]
    exact continuousU.mono (fun z hz=>⟨⟨hz.1,hz.2.trans_le va⟩,mem_univ _⟩)
  · intro z hz
    let u₁:↥(Ioo (0:ℝ) d):=⟨z.1.val,ad ▸ z.1.property⟩
    have za:z.1.val<a:=hz.trans_le va
    rw [ah,gread z za,motion u₁ za z.2,iz,ea]
  · intro z hz
    let u₁:↥(Ioo (0:ℝ) d):=⟨z.1.val,ad ▸ z.1.property⟩
    refine ⟨i (u₁,z.2),?_,bread z.1 u₁ rfl z.2⟩
    have eq:=iz (u₁,z.2)
    simpa only [cur,neg_zero,r0,H.flow.zero] using eq
  · exact fun r hr t y=>(strip r hr t y).1
  · intro u hu s z;rw [ap];exact cov u s z
  · exact fun r hr t y=>(strip r hr t y).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_fully_attained_component_of_the_one_original_R20_origin_atlas_produces_its_own_registered_material_reference_and_full_positive_degree_prices
