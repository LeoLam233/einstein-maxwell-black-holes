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
theorem the_same_proper_original_section_has_on_every_partly_missing_component_one_uniform_positive_radius_all_angle_material_recut_and_its_full_original_separated_edge_exhaustion
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,
  (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
  let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
  ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
   (∀m:U,∀n:X,H.OriginalSignedCutRayOrigin (k m.val).1 (k m.val).2 n.val↔n=b m) ∧
   ∀c:edgeComponents R.sectionSet,(c.val∩U).Nonempty→(c.val\U).Nonempty→
    ∃(T a κ:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)(d:ℝ),
      0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
      (∀s y,(F.eval s y).val=P s y.val) ∧ (∀y,F.eval T y=y) ∧ 0<d ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
      (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
          H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y)) ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
          0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y))) ∧
      (∀y:↥c.val,OriginalSelectedBalancedSectionGraphAt H R.sectionSet F G y y.val.val) ∧
      ∃ε>0,ε≤d ∧ ∃(h:ℝ×↥c.val→ℝ)(g:ℝ×↥c.val→M),
       ContinuousOn h (Ioo 0 ε×ˢuniv) ∧ ContinuousOn g (Ico 0 ε×ˢuniv) ∧
       (∀y,g (0,y)=y.val.val.point) ∧
       (∀z∈Ioo 0 ε×ˢuniv,g z=H.flow.eval (h z) (G ((z.1,z.1),F.eval (-(h z)) z.2)) ∧
         g z∈(Subtype.val:H.outside→M) '' R.sectionSet ∧ ∀t:ℝ,H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet) ↔ t=h z) ∧
       ∀y:↥c.val,∀N∈𝓝 y,∀a'>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,∀q:H.outside,l.point=q.val→q∈R.sectionSet→∃r∈Ioo (0:ℝ) (min ε a'),∃u∈N,g (r,u)=q.val :=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,iu,dyn,origin,carry,B,allC⟩:=
   the_one_balanced_tube_of_an_original_partly_missing_component_keeps_the_actual_measured_middle_normals_and_both_exhaustive_ordinary_recuts_of_the_same_degree_section H core z₀
 refine ⟨R,onto,P,k,U,b,uo,du,dyn,origin,?_⟩
 intro c seen missed
 obtain ⟨T,a,κ,tp,gt,kp,rate,unit,period,fields,K,V,cover,sep,dk,dv,uniform⟩:=allC c seen missed
 obtain ⟨F,fr,A,W,sides,dis,wo,cc,wu,wi,allAngles,D,L,op,lc,dl,dread,lread,li,O,obs,h,oo,oo',hp,sys,measure,square,legs,old⟩:=uniform
 obtain ⟨Ur,write,pack,reader,tiles,K',ε,f,ep,ks,fcover,pay,views,g,gp,g0,gT,gc,clock,diag,ct,w,wc,normal,d,dp,inc,fly,each,arms⟩:=old
 let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)
 have fixed(y:↥c.val):F.eval T y=y:=Subtype.ext ((fr T y).trans (period y.val y.property))
 subst κ
 refine ⟨T,a,Real.log a/T,F,G,d,tp,gt,kp,rfl,unit,fr,fixed,dp,inc,fly,each,?_⟩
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
 have uniqueOn(u:Bool)(j:↥c.val)(aj:j∈A u):∀ᶠ z:ℝ×↥c.val in 𝓝 (0,j),0<z.1→∀s t:ℝ,
   H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→
   H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→s=t:=by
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
   exact each_original_ordinary_arm_of_the_same_balanced_partial_component_has_a_unique_material_log_time_on_the_closed_actual_acausal_section_without_a_bound_on_its_cut_height R c P k U b u (V u) vc vo inv T a tp kp (Ur u) (write u) roots F fixed f w wc d dp ij ar each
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
 apply all_the_selected_original_section_patches_glue_to_one_uniform_material_recut_and_exhaust_each_actual_separated_edge_label_in_that_same_graph H R.sectionSet F G (fun y=>y.val.val) mC d dp FC (fun r rr y=>(inc (r,r) ⟨rr,rr⟩ y).2) patches
 intro y
 rcases allAngles (mem_univ y) with h₁|h₂|hy
 · exact uniqueOn true y h₁
 · exact uniqueOn false y h₂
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

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_proper_original_section_has_on_every_partly_missing_component_one_uniform_positive_radius_all_angle_material_recut_and_its_full_original_separated_edge_exhaustion
