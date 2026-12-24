import C30RSeatEndsTheVerySameOrdinaryMaterialReferenceGivingTheOriginalSignedCountIsSmoothAndHasFullSpacetimeRankAtEveryActualOldGraphHeightThroughoutOneGenuinePositiveStrip
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- At a positive graph point this is the defining function of an actual
finite original label, read on the original sheet in an honest angular
coordinate.  The open set is physical, not merely a subset of parameters. -/
def originalOrdinaryFourFrameFiniteConormalAtRealHeight {H:ClassificationInput (M:=M) (S:=S)}
 (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(up:Bool)
 [ChartedSpace (ℝ×ℝ) ↥c.val](J:ℝ×(ℝ×↥c.val)→M)(h:ℝ×↥c.val→ℝ)(z:ℝ×↥c.val):Prop:=
 let E:=ℝ×(ℝ×ℝ);let x:=J (z.1,h z,z.2)
 ∃(l:↥c.val)(t:ℝ)(v:SpaceModel)(A:ActualS1NativeTerminalFinitePhysicalFace H l.val.val.point t v)(O:Set M),
    let e:=chartAt (ℝ×ℝ) l
    let K:=fun w:E×ℝ=>J (w.1.1,w.2,e.symm w.1.2)
    z.2∈e.source ∧ IsOpen O ∧ x∈O ∧
    (∀p:H.outside,p.val∈O→(p∈R.sectionSet↔A.rho p.val=0)) ∧
    MDifferentiableAt STModel RModel A.rho x ∧
    (0:ℝ)<(mfderiv STModel RModel A.rho x (H.timeDirection x):ℝ) ∧
    0<orientedStationaryTime up 1*fderiv ℝ (A.rho∘K) ((z.1,e z.2),h z) ((0:E),1)

/-- Only the selected exponential's true zero-clock inverse is needed.
The stationary action then carries the *actual* positive graph back to
its own marked finite event, with variable angle and variable time. -/
private theorem joint_ordinary_section_returns_to_the_original_label_in_its_true_zero_time_chart
 {H:ClassificationInput (M:=M) (S:=S)} {C:Type*}[TopologicalSpace C]
 (up:Bool)(P:StationaryFlow C)(u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w))
 (h:ℝ×C→ℝ)(ε:ℝ)(ep:0<ε)(pc:Continuous (fun w:ℝ×C=>P.eval w.1 w.2))
 (heights:∀y:C,h (0,y)=u y ∧ ContinuousWithinAt h (Ici (0:ℝ)×ˢ(univ:Set C)) (0,y)):
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
 (∀y:C,ContinuousAt J (0,0,y))→
 (∀r∈Ioo (0:ℝ) ε,∀s w,J (r,w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J (r,w)))→
 ∀y:C,Tendsto (fun z:ℝ×C=>J (z.1,h z,z.2)) (𝓝[{w:ℝ×C|0<w.1}] ((0:ℝ),y)) (𝓝 (V (u y,y))):=by
 intro Q J jzero act
 have tr(w:ℝ×C):Tendsto (fun r:ℝ=>J (r,w)) (𝓝[>] (0:ℝ)) (𝓝 (V w)):=
   (Q.other_end_actual_canonical_exponential_along_every_physical_vector_tends_to_its_true_base (V w) (N w)).mono_left nhdsWithin_le_nhds
 have zero(w:ℝ×C):J (0,w)=V w:=by
   change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
   rw [zero_smul];exact congrArg Prod.fst (Q.actualExpPhase_zero_launch _)
 have move(s:ℝ)(y:C):H.flow.eval (orientedStationaryTime up s) (V (0,P.eval (-s) y))=V (s,y):=by
   have sf:Continuous (H.flow.eval (orientedStationaryTime up s)):=H.flow_smooth.continuous.comp (continuous_const.prodMk continuous_id)
   have eq: (fun r:ℝ=>H.flow.eval (orientedStationaryTime up s) (J (r,0,P.eval (-s) y)))=ᶠ[𝓝[>] (0:ℝ)] fun r=>J (r,s,y):=by
     filter_upwards [Ioo_mem_nhdsGT ep] with r hr
     simpa only [zero_add,←P.add,add_neg_cancel,P.zero] using (act r hr s (0,P.eval (-s) y)).symm
   exact tendsto_nhds_unique ((sf.continuousAt.tendsto.comp (tr _)).congr' eq) (tr _)
 intro y
 let F:=𝓝[{z:ℝ×C|0<z.1}] ((0:ℝ),y)
 have mono:F≤𝓝[Ici (0:ℝ)×ˢ(univ:Set C)] ((0:ℝ),y):=nhdsWithin_mono _ (fun z (p:0<z.1)=>⟨p.le,trivial⟩)
 have hh:Tendsto h F (𝓝 (u y)):=by simpa only [(heights y).1] using ((heights y).2.tendsto.mono_left mono)
 have r₀:Tendsto (Prod.fst:ℝ×C→ℝ) F (𝓝 0):=continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have yy:Tendsto (Prod.snd:ℝ×C→C) F (𝓝 y):=continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have θ:Tendsto (fun z:ℝ×C=>P.eval (-h z) z.2) F (𝓝 (P.eval (-u y) y)):=pc.continuousAt.tendsto.comp (hh.neg.prodMk_nhds yy)
 have J₀:Tendsto (fun z:ℝ×C=>J (z.1,0,P.eval (-h z) z.2)) F (𝓝 (V (0,P.eval (-u y) y))):=by
   have here: Tendsto (fun z:ℝ×C=>(z.1,(0:ℝ),P.eval (-h z) z.2)) F (𝓝 ((0:ℝ),(0:ℝ),P.eval (-u y) y)):=
     r₀.prodMk_nhds (tendsto_const_nhds.prodMk_nhds θ)
   exact (zero _ ) ▸ ((jzero _).tendsto.comp here)
 have sc:Continuous (orientedStationaryTime up):=by
   cases up
   · exact continuous_neg
   · exact continuous_id
 have result:=H.flow_smooth.continuous.continuousAt.tendsto.comp ((sc.continuousAt.tendsto.comp hh).prodMk_nhds J₀)
 rw [←move (u y) y]
 apply result.congr'
 have below:∀ᶠ z:ℝ×C in F,z.1<ε:=r₀.eventually (Iio_mem_nhds ep)
 filter_upwards [self_mem_nhdsWithin,below] with z hz less
 change H.flow.eval (orientedStationaryTime up (h z)) (J (z.1,0,P.eval (-h z) z.2))=J (z.1,h z,z.2)
 simpa only [zero_add,←P.add,add_neg_cancel,P.zero] using (act z.1 ⟨hz,less⟩ (h z) (0,P.eval (-h z) z.2)).symm

theorem the_registered_ordinary_reference_supplies_its_actual_signed_finite_conormal_at_every_point_of_its_own_original_height_on_one_true_deep_strip
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (up:Bool)(ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
 (D:PhysicalReferenceForOneOriginalMark R c)(paid:OriginalSameNativeOrdinarySourcePacket R c up D):
 let C:=↥c.val
 ∃(ch:ChartedSpace (ℝ×ℝ) C)(J:ℝ×(ℝ×C)→M)(a:ℝ),
   letI:ChartedSpace (ℝ×ℝ) C:=ch
   0<a ∧ a≤D.use ∧
   (∀z:↥(Ioo (0:ℝ) D.a)×C,∃hx:J (z.1.val,0,z.2)∈H.outside,D.b z=H.actualOrbitProjection ⟨J (z.1.val,0,z.2),hx⟩) ∧
   (∀z:↥(Ioo (0:ℝ) D.a)×C,(D.g z).val=J (z.1.val,D.h (z.1.val,z.2),z.2)) ∧
   ∀z:ℝ×C,z.1∈Ioo 0 a → originalOrdinaryFourFrameFiniteConormalAtRealHeight R c up J D.h z:=by
 classical
 intro C
 obtain ⟨ch,u,V,N,ε,ep,da,man,ps,us,vs,bound,rb,rg,doc,act,room,heights,angle,sign,inj,forward⟩:=paid
 letI:ChartedSpace (ℝ×ℝ) C:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
 let zG:=fun z:ℝ×C=>J (z.1,D.h z,z.2)
 let E:=ℝ×(ℝ×ℝ)
 let POS:Set (ℝ×C):={w|0<w.1}
 have lim:=joint_ordinary_section_returns_to_the_original_label_in_its_true_zero_time_chart (H:=H) up D.P u V N D.h ε ep ps.continuous (fun y=>⟨(heights y).1,(heights y).2.1⟩) ?_ act
 case refine_1 =>
   intro y
   obtain ⟨t,tp,inv⟩:=room
   obtain ⟨a,az,eq,sm⟩:=inv 0 ⟨neg_lt_zero.mpr tp,tp⟩ y
   exact (sm _ az).1.continuousAt
 let Good:=originalOrdinaryFourFrameFiniteConormalAtRealHeight R c up J D.h
 have localPrice(y:C):∀ᶠ z in 𝓝[POS] ((0:ℝ),y),Good z:=by
   let f:=chartAt (ℝ×ℝ) y
   let K:=fun w:E×ℝ=>J (w.1.1,w.2,f.symm w.1.2)
   let F:=𝓝[POS] ((0:ℝ),y)
   obtain ⟨t,v,A,V₀,U,vo,vDoc,fg,uo,pu,trace,price⟩:=sign y
   have base:∀ᶠ z:ℝ×C in F,zG z∈U:=by
     apply (lim y).eventually
     rw [bound y];exact uo.mem_nhds pu
   have ordinary:y.val.val.point∈H.Hplus ∨ y.val.val.point∈H.Hminus:=by
     have m:=ord y.val y.property
     cases up
     · exact Or.inr m
     · exact Or.inl m
   have full:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ ordinary y.val.val rfl
   have germ:V₀∈𝓝[H.outside] y.val.val.point:=by
     rw [←full,fg];exact self_mem_nhdsWithin
   have small:∀ᶠ z:ℝ×C in F,z.1<ε:=((continuous_fst.tendsto ((0:ℝ),y)).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds ep)
   have within:Tendsto zG F (𝓝[H.outside] y.val.val.point):=by
     apply tendsto_nhdsWithin_iff.mpr
     have atZero:V (u y,y)=y.val.val.point:=bound y
     refine ⟨?_,?_⟩
     · rw [←atZero];exact lim y
     filter_upwards [self_mem_nhdsWithin,small] with z hz hε
     exact doc z.1 ⟨hz,hε⟩ _
   have hlim:Tendsto D.h F (𝓝 (u y)):=by
     have mono:F≤𝓝[Ici (0:ℝ)×ˢ(univ:Set C)] ((0:ℝ),y):=nhdsWithin_mono _ (fun z (p:0<z.1)=>⟨p.le,trivial⟩)
     simpa only [(heights y).1] using ((heights y).2.1.tendsto.mono_left mono)
   have fc:ContinuousAt f y:=f.continuousAt (mem_chart_source _ _)
   have yr:Tendsto Prod.snd F (𝓝 y):=continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
   have rr:Tendsto Prod.fst F (𝓝 (0:ℝ)):=continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
   have atcoords:Tendsto (fun z:ℝ×C=>((z.1,f z.2),D.h z)) F (𝓝 (((0:ℝ),f y),u y)):=(rr.prodMk_nhds (fc.tendsto.comp yr)).prodMk_nhds hlim
   filter_upwards [atcoords.eventually price,within.eventually germ,base,yr.eventually (f.open_source.mem_nhds (mem_chart_source _ _))] with z cost side home ang
   have same:K ((z.1,f z.2),D.h z)=zG z:=by change J (z.1,D.h z,f.symm (f z.2))=zG z;rw [f.left_inv ang]
   rcases cost with ⟨_,sm,fut,pos⟩
   refine ⟨y,t,v,A,U∩V₀,ang,uo.inter vo,⟨home,side⟩,trace,?_,?_,pos⟩
   · change MDifferentiableAt STModel RModel A.rho (zG z)
     rw [←same];exact sm
   · change (0:ℝ)<(mfderiv STModel RModel A.rho (zG z) (H.timeDirection (zG z)):ℝ)
     rw [←same];exact fut
 let T:Set (ℝ×C):={z|0<z.1→Good z}
 have tub:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior T:=by
   rintro ⟨r,y⟩ ⟨rr,_⟩;obtain rfl:r=0:=rr
   obtain ⟨W,wn,land⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (localPrice y)
   exact mem_interior_iff_mem_nhds.mpr (mem_of_superset wn (fun z h pos=>land ⟨h,pos⟩))
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,lc⟩:=c.property
 letI:CompactSpace C:=isCompact_iff_compactSpace.mp (lc ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1)
 obtain ⟨U,W,uo,_,u0,all,rect⟩:=generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ))) (isCompact_univ (X:=C)) isOpen_interior tub
 obtain ⟨a,ap,fit⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (u0 (mem_singleton _)))
 refine ⟨ch,J,min a D.use,lt_min ap D.positive,min_le_right _ _,rb,rg,?_⟩
 intro z rz
 have lo:0<z.1:=rz.1
 have rt:z.1∈U:=fit (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos lo] using rz.2.trans_le (min_le_left _ _))
 exact (interior_subset (rect ⟨rt,all (mem_univ z.2)⟩)) lo
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_registered_ordinary_reference_supplies_its_actual_signed_finite_conormal_at_every_point_of_its_own_original_height_on_one_true_deep_strip
