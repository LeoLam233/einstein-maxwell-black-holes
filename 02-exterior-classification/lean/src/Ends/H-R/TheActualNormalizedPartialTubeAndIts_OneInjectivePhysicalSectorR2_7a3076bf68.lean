import C30RSeatEndsEveryPartlyMissingComponentOfTheOriginalDegreeOneSectionOwnsOneAndTheSameZeroTimeReferenceAndGloballyInjectiveMaterialSectionSourceOnItsEntireActualAngularBodyR2
import C30RSeatEndsTheActualPartlyMissingComponentProducesItsCountedZeroTimeReferenceTogetherWithTheSmoothNormalizationAndPhysicalAngularReadersOfThatVerySameTube
import C30RSeatEndsTheSameChosenSmoothGaugeOfTheWholeOriginalPartlyMissingTubeRetainsBothPhysicalLegsAtEveryMeasuredMiddleLabelForItsActualPositiveReference
import C30RSeatEndsTheSamePositiveOnlyBalancedSpacetimeReferenceAlreadyMakesItsZeroTimeQuotientLocallyHomeomorphicWithoutAPhysicalOriginOrABoundedRecutClockR4
import C30RSeatEndsTheSameChosenOrdinaryArmsAndActualReachedMiddleOfAPartlyMissingEndGivePositiveFourDimensionalInverseGermsAtEveryOneOfTheirOriginalAngularLabels
import C30RSeatEndsTheRealOriginalCountingPacketRetainsTheIdenticalMaterialRadiiHeightSourceAndReferenceForTheOrientedBranchSum
import C30RSeatEndsEachOriginalArmOfThePartlyMissingEndHasOnlyOneMeetingOfItsTrueMaterialStationaryLogarithmWithTheClosedPhysicalSectionAtEverySufficientlySmallProductRadiusR3
import C30RSeatEndsTheExactSeparatedMaterialSectionGermsGlueOnOneUniformPositiveWidthOfTheSameBalancedPhysicalComponentAndKeepEveryTrueSourceNearItsOwnOriginalMarkR2
import C30RSeatEndsTheEntireBalancedReferenceOfThePartlyMissingOriginalComponentRetainsItsTwoObservedPhysicalMiddleNormalsAndTheSameOldOrdinaryArmGraphs
import C30RSeatEndsTheCompactMiddleOfTheSameMarkedPartlyMissingComponentHasItsOriginalOpenMaterialLabelsItsExactDoubleVerticesAndSignedInverseAlongAllFiniteAxisPointsR2
import C30RSeatEndsEveryRealMiddleNormalRayOnItsActualCompactBodyIsAnOrderedExteriorFibreAtEverySignedLogRatioUsingOnlyTheRealReturnOfThatSamePartlyMissingComponentR2
import C30RSeatEndsTheAllTimeStationaryOrbitOfTheWholeBalancedReferenceIsLiterallyTheOldMeasuredNormalFlightAtEveryReachedAngleOfTheSamePartlyMissingEndR2
import C30RSeatEndsEachReachedOpenPieceOfAPartlyMissingComponentHasItsOwnPhysicalSectionGraphAtEveryRealOrdinaryOrDoubleMarkWithTrueSelectedSourceExhaustion
import C30RSeatEndsTheLocalRootAtAReachedTrueMarkAndTheOriginalOrdinaryArmBothGiveOneSelectedCutGermOverTheWholeTrueAngleAndItsExactUnboundedStationaryRecutR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)

/-- This result produces the marked, exhaustive positive cut at EVERY
angular label of a partially missing component, not just at its old
ordinary arms. Its orbit equation uses one and the same balanced G.
No given graph, sector exhaustion, global angular inverse of a recut,
or bound on the time of this section is an input. -/
theorem one_original_balanced_tube_and_its_actual_canonical_gauge_keep_their_own_counted_reference_its_exhaustive_recut_and_its_injective_material_source_simultaneously
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,
  (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
  let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
  ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
   (∀m:U,∀n:X,H.OriginalSignedCutRayOrigin (k m.val).1 (k m.val).2 n.val↔n=b m) ∧
   (∀v:U,∀s,∀z:U,z.val=P s v.val→b z=H.originalDoubleKillingLabel s (b v)) ∧
   ∃B:(m:X)→H.ActualDoubleAxisMark m.val,∀c:edgeComponents R.sectionSet,(c.val∩U).Nonempty→(c.val\U).Nonempty→
    ∃(T a κ:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)(d:ℝ),
      0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
      (∀s y,(F.eval s y).val=P s y.val) ∧ (∀y,F.eval T y=y) ∧
      (∀z:U,z.val∈c.val→let m:=b z;let p:=m.val.point
        H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
          H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
          H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
          2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a) ∧ 0<d ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
      (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
          H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y)) ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
          0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y))) ∧
      (∃K V:Bool→Set E,c.val⊆U∪(V true∪V false) ∧ c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧ ActualCountedPartialReferenceRemembersItsOwnCanonicalAngularGauge R c P k U b B K V T a F G) ∧
      (∀y:↥c.val,OriginalSelectedBalancedSectionGraphAt H R.sectionSet F G y y.val.val) ∧
      ∃ε>0,ε≤d ∧ ∃(h:ℝ×↥c.val→ℝ)(g:ℝ×↥c.val→M),
       ContinuousOn h (Ioo 0 ε×ˢuniv) ∧ ContinuousOn g (Ico 0 ε×ˢuniv) ∧
       (∀y,g (0,y)=y.val.val.point) ∧
       (∀z∈Ioo 0 ε×ˢuniv,g z=H.flow.eval (h z) (G ((z.1,z.1),F.eval (-(h z)) z.2)) ∧
         g z∈(Subtype.val:H.outside→M) '' R.sectionSet ∧ ∀t:ℝ,H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet) ↔ t=h z) ∧
       (∀y:↥c.val,∀N∈𝓝 y,∀a'>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,∀q:H.outside,l.point=q.val→q∈R.sectionSet→∃r∈Ioo (0:ℝ) (min ε a'),∃u∈N,g (r,u)=q.val) ∧
       ∃D:PhysicalReferenceForOneOriginalMark R c,D.P=F ∧ D.h=h ∧ D.use≤ε ∧ D.a≤d ∧
         (∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,∃p:H.actualOutsideOpen,p.val=G ((z.1.val,z.1.val),z.2) ∧ D.b z=H.actualOrbitProjection p) ∧
         (∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,z.1.val<D.use→(D.g z).val=g (z.1.val,z.2)) ∧
         ∃s>0,s≤D.use ∧ Set.InjOn D.g {z|z.1.val<s} :=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,iu,dyn,origin,carry,B,allC⟩:=
   the_same_canonically_normalized_reference_of_the_original_partly_missing_component_keeps_its_actual_two_measured_legs_together_with_the_smooth_angular_representatives H core z₀
 refine ⟨R,onto,P,k,U,b,uo,du,iu,dyn,origin,carry,B,?_⟩
 intro c seen missed
 obtain ⟨T,a,κ,tp,gt,kp,rate,unit,period,fields,K,V,cover,sep,dk,dv,uniform⟩:=allC c seen missed
 obtain ⟨F,fr,A,W,sides,dis,wo,cc,wu,wi,allAngles,D,L,op,lc,dl,dread,lread,li,O,obs,h,oo,oo',hp,sys,measure,square,legs,old⟩:=uniform
 obtain ⟨Ur,write,pack,reader,tiles,K',ε,f,ep,ks,fcover,pay,views,g,gp,g0,gT,gc,clock,diag,ct,w,wc,normal,armRead,midRead,d,dp,inc,fly,each⟩:=old
 let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)
 have fixed(y:↥c.val):F.eval T y=y:=Subtype.ext ((fr T y).trans (period y.val y.property))
 subst κ
 have arms:∀s j,j∈A s→OriginalPositiveOldSectionGraphAt H R.sectionSet F G j j.val.val.point:=by
   intro s j aj
   obtain ⟨kc,kv,vo,ordinary,vc,inv,arm,_,roots⟩:=pack s
   have jV:j.val∈V s:=(sides s).2.2.1 (subset_closure aj)
   let i:V s:=⟨j.val,jV⟩
   have center:i∈Ur s i:=by
     obtain ⟨ch,man,_,_,_,_,_,_,_,_,_,_,views,_⟩:=arm
     letI :ChartedSpace Ω (V s):=ch
     letI :IsManifold 𝓘(ℝ,Ω) ∞ (V s):=man
     obtain ⟨d,l,v,_,_,_,_,_,_,m,_,ctr,_⟩:=views
     rw [←m];exact (ctr i).2
   let idx:OriginalMixedNormalPatchIndex V:=some ⟨s,i⟩
   have present: j∈originalMixedNormalPatchRoom (Subtype.val:↥c.val→_) A W V Ur idx:=by
     refine ⟨aj,?_⟩
     change originalMaterialOpenLift Subtype.val (V s) i j∈Ur s i
     rw [originalMaterialOpenLift_val Subtype.val (V s) i j jV];exact center
   let incl:↥(V s)→↥c.val:=fun z=>⟨z.val,vc z.property⟩
   have ic:Continuous incl:=continuous_subtype_val.subtype_mk _
   let fwd:=fun z:Ω×↥(V s)=>(z.1,incl z.2)
   have fC:Continuous fwd:=continuous_fst.prodMk (ic.comp continuous_snd)
   have atj:fwd (0,i)=(0,j):=rfl
   have ft:Tendsto fwd (𝓝 (0,i)) (𝓝 (0,j)):=atj ▸ fC.continuousAt.tendsto
   have ar:∀ᶠ z:Ω×(V s) in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,incl z.2)=write s i z:=by
     filter_upwards [ft.eventually (views idx j present)] with z eq
     intro ap bp
     have hh:=eq ap bp
     change f (z.1,incl z.2)=write s i (z.1,originalMaterialOpenLift Subtype.val (V s) i (incl z.2)) at hh
     rw [originalMaterialOpenLift_val Subtype.val (V s) i (incl z.2) z.2.property] at hh
     exact hh
   exact every_original_finite_ordinary_arm_has_its_exhaustive_actual_degree_section_graph_in_the_full_component_angle_and_the_same_whole_tube_balanced_zero_time_reference R c P k U b s (V s) vc vo inv T a (Ur s) (write s) roots F fixed f w wc d dp i ar each
 refine ⟨T,a,Real.log a/T,F,G,d,tp,gt,kp,rfl,unit,fr,fixed,fields,dp,inc,fly,each,?_,?_⟩
 · refine ⟨K,V,cover,sep,dk,dv,fr,A,W,sides,dis,wo,cc,wu,wi,allAngles,D,L,op,lc,dl,dread,lread,li,O,obs,h,oo,oo',hp,sys,measure,square,legs,Ur,write,pack,reader,tiles,K',ε,f,ep,ks,fcover,pay,views,g,gp,g0,gT,gc,clock,diag,ct,w,wc,normal,armRead,midRead,rfl,d,dp,inc,fly,each⟩
 let wm:W⊆Subtype.val ⁻¹' U:=subset_closure.trans wu
 let i:=fun m:↥W=>b ⟨m.val.val,wm m.property⟩
 have links:=the_open_reached_middle_of_the_same_marked_component_recognizes_its_true_origins_and_paid_signed_rooms_everywhere_on_both_finite_axes R c P k U b dyn origin W wo wu L lread B h hp T a gt fields square
 obtain ⟨embedding,origins,vec,axes⟩:=links
 have member(m:↥W):i m∈L:=(lread _).mpr ⟨m.val,subset_closure m.property,wm m.property,rfl⟩
 obtain ⟨η,ηp,past⟩:=the_measured_normals_on_the_actual_compact_middle_of_a_partly_missing_end_have_the_true_ordered_exterior_cylinder_for_all_logarithmic_times_with_their_same_old_angular_labels H L lc B h legs T a gt vec
 have kt:Real.log a/(Real.log a/T)=T:=by field_simp [tp.ne',(Real.log_pos gt).ne']
 have orbits:=every_reached_angular_mark_of_the_same_balanced_partial_component_reads_all_its_stationary_log_times_in_the_actual_observer_normal_exponential R c U b B h W wo wm F f w wc (Real.log a/T) T a d gt kp kt dp fixed (fun m=>vec _ (member m))
   (fun y hy=>views none y hy) each
 let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let J:=fun (r s:ℝ)(m:↥W)=>H.actualExpBase (phase (i m) (r*Real.exp (s+(-w m.val))) (r*Real.exp (-(s+(-w m.val)))))
 have out(r:ℝ)(rr:r∈Ioo 0 η)(s:ℝ)(m:↥W):J r s m∈H.outside:=
   ((past r rr (i m) (member m)).1 (s+(-w m.val))).2.1
 have order(r:ℝ)(rr:r∈Ioo 0 η)(s t:ℝ)(st:s<t)(m:↥W):Chronological H.g H.timeDirection (J r s m) (J r t m):=
   (past r rr (i m) (member m)).2 _ _ (by linarith)
 have recut:=each_observed_mark_of_an_open_reached_piece_has_a_locally_injective_genuine_positive_material_graph_of_the_same_section_exhausting_its_own_selected_label_at_arbitrarily_small_radius R dyn.mark (fun m:↥W=>m.val.val) i embedding.continuous (fun m=>(origins m).1) (fun m=>(origins m).2) B h hp (fun m=>legs _ (member m)) (fun m:↥W=> -w m.val) (wc.comp continuous_subtype_val).neg η ηp out order axes
 have patches:∀y:↥c.val,OriginalSelectedBalancedSectionGraphAt H R.sectionSet F G y y.val.val:=by
   intro y
   rcases allAngles (mem_univ y) with plus|minus|reached
   · exact the_old_ordinary_arm_graph_already_exhausts_the_true_chosen_separated_label_at_that_same_whole_surface_angle H R.sectionSet F G y y.val.val (arms true y plus)
   · exact the_old_ordinary_arm_graph_already_exhausts_the_true_chosen_separated_label_at_that_same_whole_surface_angle H R.sectionSet F G y y.val.val (arms false y minus)
   · let m:↥W:=⟨y,reached⟩
     obtain ⟨v,vp,Z,zo,ym,t,tc,sc,cuts,lim,inje,sel⟩:=recut m
     apply a_reached_selected_local_graph_with_its_true_material_orbit_formula_at_all_log_heights_is_exhaustive_in_the_actual_full_angle_not_only_the_open_reached_coordinate H R.sectionSet F G W wo y.val.val m (Real.log a/T) v vp.1 Z zo ym t J tc lim (fun z hz=>(cuts z hz).1) _ sel
     simpa only [J,sub_eq_add_neg] using orbits m
 refine ⟨patches,?_⟩
 have onArm(u:Bool)(j:↥c.val)(aj:j∈A u):(∀ᶠ z:ℝ×↥c.val in 𝓝 (0,j),0<z.1→∀s t:ℝ,
   H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→
   H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→s=t) ∧ OriginalPositiveQuadrantRoomGerm f j ∧ OriginalLocallyInjectivePositiveMaterialSectionAt H R.sectionSet F G j:=by
   obtain ⟨_,_,vo,_,vc,inv,arm,_,roots⟩:=pack u
   have jV:j.val∈V u:=(sides u).2.2.1 (subset_closure aj)
   let ij:V u:=⟨j.val,jV⟩
   have center:ij∈Ur u ij:=by
     obtain ⟨ch,man,_,_,_,_,_,_,_,_,_,_,vp,_⟩:=arm
     letI :ChartedSpace Ω (V u):=ch
     letI :IsManifold 𝓘(ℝ,Ω) ∞ (V u):=man
     obtain ⟨d',l,v,_,_,_,_,_,_,m,_,ctr,_⟩:=vp
     rw [←m];exact (ctr ij).2
   let idx:OriginalMixedNormalPatchIndex V:=some ⟨u,ij⟩
   have present:j∈originalMixedNormalPatchRoom (Subtype.val:↥c.val→_) A W V Ur idx:=by
     refine ⟨aj,?_⟩
     change originalMaterialOpenLift Subtype.val (V u) ij j∈Ur u ij
     rw [originalMaterialOpenLift_val Subtype.val (V u) ij j jV];exact center
   let incl:↥(V u)→↥c.val:=fun z=>⟨z.val,vc z.property⟩
   have ic:Continuous incl:=continuous_subtype_val.subtype_mk _
   let fwd:=fun z:Ω×↥(V u)=>(z.1,incl z.2)
   have fC:Continuous fwd:=continuous_fst.prodMk (ic.comp continuous_snd)
   have atj:fwd (0,ij)=(0,j):=rfl
   have ft:Tendsto fwd (𝓝 (0,ij)) (𝓝 (0,j)):=atj ▸ fC.continuousAt.tendsto
   have ar:∀ᶠ z:Ω×(V u) in 𝓝 (0,ij),0<z.1.1→0<z.1.2→f (z.1,incl z.2)=write u ij z:=by
     filter_upwards [ft.eventually (views idx j present)] with z eq
     intro ap bp
     have hh:=eq ap bp
     change f (z.1,incl z.2)=write u ij (z.1,originalMaterialOpenLift Subtype.val (V u) ij (incl z.2)) at hh
     rw [originalMaterialOpenLift_val Subtype.val (V u) ij (incl z.2) z.2.property] at hh
     exact hh
   exact ⟨each_original_ordinary_arm_of_the_same_balanced_partial_component_has_a_unique_material_log_time_on_the_closed_actual_acausal_section_without_a_bound_on_its_cut_height R c P k U b u (V u) vc vo inv T a tp kp (Ur u) (write u) roots F fixed f w wc d dp ij ar each,the_actual_registered_arm_inverse_on_its_genuine_open_quadrant_survives_in_the_same_whole_angular_material_reference R c P k U b u (V u) vc vo inv T a (Ur u) (write u) roots f ij ar,the_actual_finite_ordinary_arms_of_the_partly_missing_original_component_have_genuine_locally_injective_positive_material_section_patches_in_the_original_marked_full_component_angular_coordinates R c P k U b u (V u) vc vo inv T a kp (Ur u) (write u) roots F fixed f w wc d dp ij ar each⟩
 have mC:Continuous (fun y:↥c.val=>y.val.val.point):=OriginalExteriorSideGerm.point_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
 have FC:Continuous (fun z:ℝ×↥c.val=>F.eval z.1 z.2):=by
   have eq:(fun z:ℝ×↥c.val=>(F.eval z.1 z.2).val)=(fun z:ℝ×↥c.val=>P z.1 z.2.val):=funext (fun z=>fr z.1 z.2)
   apply continuous_induced_rng.mpr
   change Continuous (fun z:ℝ×↥c.val=>(F.eval z.1 z.2).val)
   rw [eq]
   exact dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
 letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,cl⟩:=c.property
 have cK:IsCompact c.val:=cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
 letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp cK
 have uniq(y:↥c.val):∀ᶠ z:ℝ×↥c.val in 𝓝 (0,y),0<z.1→∀s t:ℝ,
   H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→
   H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→s=t:=by
   rcases allAngles (mem_univ y) with h₁|h₂|hy
   · exact (onArm true y h₁).1
   · exact (onArm false y h₂).1
   · let m:↥W:=⟨y,hy⟩
     let Q:=originalMaterialOpenLift (C:=↥c.val) id W m
     have qc:Tendsto Q (𝓝 y) (𝓝 m):=originalMaterialOpenLift_tendsto id continuous_id W wo m y hy
     have qt:Tendsto (fun z:ℝ×↥c.val=>(z.1,Q z.2)) (𝓝 ((0:ℝ),y)) (𝓝 ((0:ℝ),m)):=continuous_fst.continuousAt.tendsto.prodMk_nhds (qc.comp continuous_snd.continuousAt.tendsto)
     have yy:∀ᶠ z:ℝ×↥c.val in 𝓝 ((0:ℝ),y),z.2∈W:=(continuous_snd.tendsto _).eventually (wo.mem_nhds hy)
     have rr:∀ᶠ z:ℝ×↥c.val in 𝓝 ((0:ℝ),y),z.1<η:=(continuous_fst.tendsto _).eventually (Iio_mem_nhds ηp)
     have free:=(H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events R.sectionSet R.acausal).1
     filter_upwards [qt.eventually (orbits m),yy,rr] with z arm wz rη
     intro rpos
     have back:(Q z.2).val=z.2:=by rw [show Q z.2=(⟨z.2,wz⟩:↥W) from originalMaterialOpenLift_val id W m z.2 wz]
     let κ':=Real.log a/T
     have eq(s:ℝ):J z.1 (κ'*s) (Q z.2)=H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2)):=by
       have v:=arm rpos (κ'*s)
       have div:(κ'*s)/κ'=s:=by field_simp [show κ'≠0 from kp.ne']
       change J z.1 (κ'*s) (Q z.2)=H.flow.eval ((κ'*s)/κ') (G ((z.1,z.1),F.eval (-((κ'*s)/κ')) (Q z.2).val)) at v
       rwa [div,back] at v
     intro s t hs ht
     rw [←eq s] at hs
     rw [←eq t] at ht
     rcases lt_trichotomy s t with hst|hst|hst
     · exact False.elim (free _ hs _ ht (order z.1 ⟨rpos,rη⟩ _ _ (mul_lt_mul_of_pos_left hst kp) (Q z.2)))
     · exact hst
     · exact False.elim (free _ ht _ hs (order z.1 ⟨rpos,rη⟩ _ _ (mul_lt_mul_of_pos_left hst kp) (Q z.2)))
 obtain ⟨γ,γp,γd,hh,gg,hc,ggc,rim,values,cov⟩:=all_the_selected_original_section_patches_glue_to_one_uniform_material_recut_and_exhaust_each_actual_separated_edge_label_in_that_same_graph H R.sectionSet F G (fun y=>y.val.val) mC d dp FC (fun r rr y=>(inc (r,r) ⟨rr,rr⟩ y).2) patches uniq

 have sourcePatch(y:↥c.val):OriginalLocallyInjectivePositiveMaterialSectionAt H R.sectionSet F G y:=by
   rcases allAngles (mem_univ y) with hy|hy|hy
   · exact (onArm true y hy).2.2
   · exact (onArm false y hy).2.2
   · let m:↥W:=⟨y,hy⟩
     obtain ⟨v,vp,Z,zo,ym,t,tc,sc,cuts,lim,inje,sel⟩:=recut m
     apply each_mark_of_an_open_reached_piece_lifts_its_actual_positive_injective_recut_to_the_full_original_component_without_bounding_its_stationary_time H R.sectionSet F G W wo m (Real.log a/T) v vp.1 Z zo ym t J (fun z hz=>(cuts z hz).1) inje
     simpa only [J,sub_eq_add_neg] using orbits m
 letI :LocallyConnectedSpace ↥c.val:=the_actual_whole_marked_component_of_the_original_degree_section_is_locally_connected_in_its_own_intrinsic_topology R c
 obtain ⟨σ,σa,oneG⟩:=the_unbounded_true_stationary_cut_height_and_its_real_marked_positive_injective_patches_make_the_same_full_component_material_source_one_to_one_at_a_uniform_deep_width R c F G γ γp hh gg ggc rim values cov sourcePatch
 have middle:=the_actual_observed_middle_open_angular_inclusion_preserves_the_positive_room_germs_of_the_very_same_original_mixed_material_writer R c U b B h W wo wm embedding f (fun y hy=>views none y hy) (by
   obtain ⟨v,vp,reg⟩:=square
   exact ⟨v,vp,fun m a b hA hB=>reg (i m) (member m) a b hA hB⟩)
 have nat(y:↥c.val):OriginalPositiveQuadrantRoomGerm f y:=by
   rcases allAngles (mem_univ y) with h₁|h₂|h₃
   · exact (onArm true y h₁).2.1
   · exact (onArm false y h₂).2.1
   · exact middle y h₃
 obtain ⟨δ,δp,regular⟩:=compact_true_positive_quadrant_inverse_germs_supply_one_uniform_positive_diagonal_of_the_original_balanced_material_reference f w wc nat
 let d₀:=min δ d
 let a₀:=min γ d₀
 have d₀p:0<d₀:=lt_min δp dp
 have a₀p:0<a₀:=lt_min γp d₀p
 have d₀d:d₀≤d:=min_le_right _ _
 have d₀δ:d₀≤δ:=min_le_left _ _
 have a₀d:a₀≤d₀:=min_le_right _ _
 have a₀γ:a₀≤γ:=min_le_left _ _
 have outside(r:ℝ)(rr:r∈Ioo (0:ℝ) d₀)(y:↥c.val):G ((r,r),y)∈H.outside:=by
   have hrd:r∈Ioo (0:ℝ) d:=⟨rr.1,rr.2.trans_le d₀d⟩
   exact (inc (r,r) ⟨hrd,hrd⟩ y).1
 have smaller(n:Ω)(hn:n∈truePositiveNormalSquare d₀):n∈truePositiveNormalSquare d:=
   ⟨⟨hn.1.1,hn.1.2.trans_le d₀d⟩,⟨hn.2.1,hn.2.2.trans_le d₀d⟩⟩
 let j:=fun z:↥(Ioo (0:ℝ) d₀)×↥c.val=>(⟨G ((z.1.val,z.1.val),z.2),outside _ z.1.property z.2⟩:H.actualOutsideOpen)
 have nb:IsLocalHomeomorph (fun z=>H.actualOrbitProjection (j z)):=(
    the_balanced_original_positive_material_writers_already_pay_the_native_local_inverse_of_their_actual_zero_time_quotient_reference H F FC G (Real.log a/T) d₀ kp d₀p outside
      (fun s n hn hv y=>fly s n (smaller _ hn) (smaller _ hv) y)
      (fun r rr y=>regular r ⟨rr.1,rr.2.trans_le d₀δ⟩ y)).1
 have times(r:ℝ)(rr:r∈Ioo 0 a₀):Continuous (fun y:↥c.val=>hh (r,y)):=
   hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨⟨rr.1,rr.2.trans_le a₀γ⟩,mem_univ _⟩)
 have closed:ContinuousOn gg (Ico 0 a₀×ˢuniv):=ggc.mono (fun _ zz=>⟨⟨zz.1.1,zz.1.2.trans_le a₀γ⟩,zz.2⟩)
 have cov'(y:↥c.val)(v:ℝ)(vp:0<v):∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a₀,r<v ∧ ∃z:↥c.val,gg (r,z)=p.val:=by
   filter_upwards [cov y univ univ_mem (min v a₀) (lt_min vp a₀p)] with l hit
   intro p hp ps
   obtain ⟨r,rr,z,_,eq⟩:=hit p hp ps
   have rv:r<v ∧ r<a₀:=lt_min_iff.mp (lt_min_iff.mp rr.2).2
   exact ⟨r,⟨rr.1,rv.2⟩,rv.1,z,eq⟩
 obtain ⟨D',ad,us,pf,ph,rb,rg⟩:=the_actual_material_reference_and_the_same_closed_recut_produce_one_original_counting_packet_with_the_exact_original_radius_height_source_and_stationary_projection R c d₀ a₀ a₀p a₀d F FC hh times j nb gg closed rim (fun r ra y=>by
   have v:=values (r.val,y) ⟨⟨r.property.1,ra.trans_le a₀γ⟩,mem_univ _⟩
   exact ⟨v.2.1,v.1⟩) cov'
 have gread(z:↥(Ioo (0:ℝ) D'.a)×↥c.val)(zz:z.1.val<D'.use):(D'.g z).val=gg (z.1.val,z.2):=rg z (zz.trans_eq us)
 refine ⟨γ,γp,γd,hh,gg,hc,ggc,rim,values,cov,D',pf,ph,us.trans_le a₀γ,ad.trans_le d₀d,?_,gread,?_⟩
 · intro z
   let s:↥(Ioo (0:ℝ) d₀):=⟨z.1.val,⟨z.1.property.1,z.1.property.2.trans_eq ad⟩⟩
   exact ⟨j (s,z.2),rfl,rb z.1 s rfl z.2⟩
 let v:=min σ D'.use
 have vp:0<v:=lt_min σa.1 (show 0<D'.use from us.symm ▸ a₀p)
 refine ⟨v,vp,min_le_right _ _,?_⟩
 intro z hz w hw eq
 have h₁:z.1.val<σ:=hz.trans_le (min_le_left _ _)
 have h₂:w.1.val<σ:=hw.trans_le (min_le_left _ _)
 have h₃:z.1.val<D'.use:=hz.trans_le (min_le_right _ _)
 have h₄:w.1.val<D'.use:=hw.trans_le (min_le_right _ _)
 have same:gg (z.1.val,z.2)=gg (w.1.val,w.2):=(gread z h₃).symm.trans ((congrArg Subtype.val eq).trans (gread w h₄))
 have eq':(z.1.val,z.2)=(w.1.val,w.2):=oneG ⟨⟨z.1.property.1,h₁⟩,mem_univ _⟩ ⟨⟨w.1.property.1,h₂⟩,mem_univ _⟩ same
 exact Prod.ext (Subtype.ext (congrArg (fun a:ℝ×↥c.val=>a.1) eq')) (congrArg (fun a:ℝ×↥c.val=>a.2) eq')

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_original_balanced_tube_and_its_actual_canonical_gauge_keep_their_own_counted_reference_its_exhaustive_recut_and_its_injective_material_source_simultaneously
