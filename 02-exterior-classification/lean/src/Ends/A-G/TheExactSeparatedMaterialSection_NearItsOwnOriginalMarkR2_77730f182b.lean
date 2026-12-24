import C30RSeatEndsTheLocalRootAtAReachedTrueMarkAndTheOriginalOrdinaryArmBothGiveOneSelectedCutGermOverTheWholeTrueAngleAndItsExactUnboundedStationaryRecutR2
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][CompactSpace C]
local notation "Ω" => (ℝ×ℝ)

/-- A *single* real stationary height on the entire compact original angular
component. At the finite edge only the spacetime point extends, never the
real clock itself. The selected-side exhaustion in the conclusion is for
the very same globally chosen h,g, including coinciding spacetime events
having distinct original side labels. -/
theorem all_the_selected_original_section_patches_glue_to_one_uniform_material_recut_and_exhaust_each_actual_separated_edge_label_in_that_same_graph
 (H:ClassificationInput (M:=M) (S:=S))(S₁:Set H.outside)(F:StationaryFlow C)(G:Ω×C→M)
 (mark:C→ActualS1OriginalLabel H)(mC:Continuous (fun y=>(mark y).point))(d:ℝ)(dp:0<d)
 (FC:Continuous (fun z:ℝ×C=>F.eval z.1 z.2))
 (diag:∀r∈Ioo 0 d,∀y:C,ContinuousAt G ((r,r),y))
 (patch:∀y:C,OriginalSelectedBalancedSectionGraphAt H S₁ F G y (mark y))
 (uniq:∀y:C,∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→∀s t:ℝ,
   H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' S₁)→
   H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' S₁)→s=t):
 ∃a>0,a≤d ∧ ∃(h:ℝ×C→ℝ)(g:ℝ×C→M),ContinuousOn h (Ioo 0 a×ˢuniv) ∧ ContinuousOn g (Ico 0 a×ˢuniv) ∧
   (∀y,g (0,y)=(mark y).point) ∧
   (∀z∈Ioo 0 a×ˢuniv,g z=H.flow.eval (h z) (G ((z.1,z.1),F.eval (-(h z)) z.2)) ∧
     g z ∈ (Subtype.val:H.outside→M) '' S₁ ∧
     ∀s:ℝ,H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' S₁) ↔ s=h z) ∧
   ∀y:C,∀N∈𝓝 y,∀b>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 (mark y),∀q:H.outside,l.point=q.val→q∈S₁→
     ∃r∈Ioo (0:ℝ) (min a b),∃u∈N,g (r,u)=q.val:=by
 classical
 let A:Set M:=(Subtype.val:H.outside→M) '' S₁
 let J:=fun (z:ℝ×C)(s:ℝ)=>H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))
 let h:=fun z:ℝ×C=>if e:∃k:ℝ,J z k∈A then e.choose else 0
 let g:=fun z:ℝ×C=>if 0<z.1 then J z (h z) else (mark z.2).point
 have sel(z:ℝ×C)(t:ℝ)(hit:J z t∈A):J z (h z)∈A:=by
   simpa only [h,dif_pos (show ∃k:ℝ,J z k∈A from ⟨t,hit⟩)] using (show ∃k:ℝ,J z k∈A from ⟨t,hit⟩).choose_spec
 choose height Y base ct fit exhaust using patch
 have eqs(y:C):∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),0<z.1→h z=height y z ∧ g z=Y y z ∧ J z (h z)∈A ∧
     ∀s:ℝ,J z s∈closure A ↔ s=h z:=by
   filter_upwards [fit y,uniq y] with z φ u
   intro pos
   obtain ⟨_,read,q,ev,inc⟩:=φ pos
   have jt:J z (height y z)∈A:=⟨q,inc,ev.trans read⟩
   have jh:=sel z (height y z) jt
   have ht:=u pos (h z) (height y z) (subset_closure jh) (subset_closure jt)
   exact ⟨ht,(if_pos pos).trans ((congrArg (J z) ht).trans read.symm),jh,
     fun s=>⟨fun hs=>u pos s (h z) hs (subset_closure jh),fun eq=>eq.symm ▸ subset_closure jh⟩⟩
 let K:Set (ℝ×C):={z|0<z.1→ContinuousAt h z ∧ ContinuousAt g z ∧ g z∈A ∧ ∀s:ℝ,J z s∈closure A↔s=h z}
 have localK(y:C):K∈𝓝 ((0:ℝ),y):=by
   have within:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),z.1<d:=(continuous_fst.tendsto _).eventually (Iio_mem_nhds dp)
   filter_upwards [(eqs y).eventually_nhds,fit y,within] with z germ φ zd
   intro zp
   have openpos:∀ᶠ z':ℝ×C in 𝓝 z,0<z'.1:=(continuous_fst.tendsto z).eventually (Ioi_mem_nhds zp)
   have ht:h=ᶠ[𝓝 z] height y:=by filter_upwards [germ,openpos] with u hu hp using (hu hp).1
   have hc:ContinuousAt h z:=(φ zp).1.congr_of_eventuallyEq ht
   have θ:ContinuousAt (fun u:ℝ×C=>F.eval (-(h u)) u.2) z:=FC.continuousAt.comp (f:=fun u:ℝ×C=>(-(h u),u.2)) (hc.neg.prodMk continuousAt_snd)
   have γ:ContinuousAt (fun u:ℝ×C=>G ((u.1,u.1),F.eval (-(h u)) u.2)) z:=(diag z.1 ⟨zp,zd⟩ _).comp (f:=fun u:ℝ×C=>((u.1,u.1),F.eval (-(h u)) u.2)) ((continuousAt_fst.prodMk continuousAt_fst).prodMk θ)
   have jc:ContinuousAt (fun u:ℝ×C=>J u (h u)) z:=H.flow_smooth.continuous.continuousAt.comp (f:=fun u:ℝ×C=>(h u,G ((u.1,u.1),F.eval (-(h u)) u.2))) (hc.prodMk γ)
   have read:g=ᶠ[𝓝 z] fun u=>J u (h u):=openpos.mono fun u hu=>if_pos hu
   exact ⟨hc,jc.congr_of_eventuallyEq read,((read.self_of_nhds).symm ▸ ((germ.self_of_nhds zp).2.2.1)),(germ.self_of_nhds zp).2.2.2⟩
 have cover:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior K:=by
   rintro ⟨r,y⟩ ⟨r0,_⟩;change r=0 at r0;subst r;exact mem_interior_iff_mem_nhds.mpr (localK y)
 obtain ⟨U,V,ou,_,u0,vc,all⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior cover
 obtain ⟨δ,δp,ball⟩:=Metric.mem_nhds_iff.mp (ou.mem_nhds (u0 (mem_singleton (0:ℝ))))
 let a:=min δ d;have ap:0<a:=lt_min δp dp
 have use(z:ℝ×C)(hr:z.1∈Ioo 0 a):z∈K:=by
   have zu:z.1∈U:=ball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1];exact hr.2.trans_le (min_le_left δ d))
   exact interior_subset (all ⟨zu,vc (mem_univ _)⟩)
 have point(y:C):g (0,y)=(mark y).point:=if_neg (lt_irrefl _)
 have edge(y:C):ContinuousAt g (0,y):=by
   change Tendsto g (𝓝 ((0:ℝ),y)) (𝓝 (g (0,y)))
   rw [point y]
   intro N near
   have lim:= (ct y).tendsto
   rw [base y] at lim
   have old:Tendsto (fun z:ℝ×C=>(mark z.2).point) (𝓝 ((0:ℝ),y)) (𝓝 (mark y).point):=(mC.comp continuous_snd).tendsto _
   change {z:ℝ×C|g z∈N}∈𝓝 ((0:ℝ),y)
   have yn:{z:ℝ×C|Y y z∈N}∈𝓝 ((0:ℝ),y):=lim near
   have onh:{z:ℝ×C|(mark z.2).point∈N}∈𝓝 ((0:ℝ),y):=old near
   filter_upwards [yn,onh,eqs y] with z yz oz reg
   by_cases pos:0<z.1
   · exact (reg pos).2.1.symm ▸ yz
   · simpa only [g,if_neg pos] using oz
 refine ⟨a,ap,min_le_right δ d,h,g,(fun z hz=>((use z hz.1) hz.1.1).1.continuousWithinAt),?_,point,?_,?_⟩
 · rintro ⟨r,y⟩ pos
   rcases eq_or_lt_of_le pos.1.1 with zero|gt
   · change (0:ℝ)=r at zero
     subst r;exact (edge y).continuousWithinAt
   · exact ((use (r,y) ⟨gt,pos.1.2⟩) gt).2.1.continuousWithinAt
 · intro z hz
   exact ⟨if_pos hz.1.1,((use z hz.1) hz.1.1).2.2⟩
 · intro y N near b bp
   have gr: {z:ℝ×C|0<z.1→g z=Y y z}∈𝓝 ((0:ℝ),y):=(eqs y).mono (fun z h p=>(h p).2.1)
   obtain ⟨L,lN,V,vN,rect⟩:=mem_nhds_prod_iff.mp gr
   obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp lN
   let d':=min (min a b) ε
   filter_upwards [exhaust y (N∩V) (inter_mem near vN) d' (lt_min (lt_min ap bp) ep)] with l pick
   intro q eq inc
   obtain ⟨r,rr,m,mm,hit⟩:=pick q eq inc
   have rL:r∈L:=ball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rr.1];exact rr.2.trans_le (min_le_right _ _))
   exact ⟨r,⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩,m,mm.1,(rect ⟨rL,mm.2⟩ rr.1).trans hit⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_the_selected_original_section_patches_glue_to_one_uniform_material_recut_and_exhaust_each_actual_separated_edge_label_in_that_same_graph
