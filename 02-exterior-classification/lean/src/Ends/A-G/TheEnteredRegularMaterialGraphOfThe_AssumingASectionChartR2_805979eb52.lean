import C30RSeatEndsTheTrueOriginalDegreeSectionMakesItsActualDifferentiableHeightSmoothInEveryNativeMaterialBaseChartAndSuppliesTheSameRegularZeroEquationAtTheOriginalEventR2
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem continuous_germ_inverse_makes_true_open_graph
 {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](w:X→Y)(v:Y→X)(x:X)
 (left:∀ᶠ z in 𝓝 x,v (w z)=z ∧ ContinuousAt w z)
 (right:∀ᶠ p in 𝓝 (w x),w (v p)=p ∧ ContinuousAt v p):
 ∃c:OpenPartialHomeomorph Y X,w x∈c.source ∧ x∈c.target ∧ c (w x)=x ∧
     (c:Y→X)=v ∧ (c.symm:X→Y)=w:=by
 classical
 obtain ⟨A,hA,Ao,Ax⟩:=mem_nhds_iff.mp left
 obtain ⟨B,hB,Bo,Bp⟩:=mem_nhds_iff.mp right
 have wl : ContinuousOn w A:=fun z hz=>(hA hz).2.continuousWithinAt
 have vr : ContinuousOn v B:=fun p hp=>(hB hp).2.continuousWithinAt
 let c:OpenPartialHomeomorph Y X:= {
   toFun:=v
   invFun:=w
   source:=B∩v ⁻¹' A
   target:=A∩w ⁻¹' B
   map_source':=by
     intro p hp;refine ⟨hp.2,?_⟩
     change w (v p)∈B
     rw [(hB hp.1).1];exact hp.1
   map_target':=by
     intro z hz;refine ⟨hz.2,?_⟩
     change v (w z)∈A
     rw [(hA hz.1).1];exact hz.1
   left_inv':=by intro p hp;exact (hB hp.1).1
   right_inv':=by intro z hz;exact (hA hz.1).1
   open_source:=vr.isOpen_inter_preimage Bo Ao
   open_target:=wl.isOpen_inter_preimage Ao Bo
   continuousOn_toFun:=vr.mono inter_subset_left
   continuousOn_invFun:=wl.mono inter_subset_left }
 have fixed:v (w x)=x:=(hA Ax).1
 refine ⟨c,⟨Bp,?_⟩,⟨Ax,Bp⟩,fixed,rfl,rfl⟩
 change v (w x)∈A
 rwa [fixed]

/-- These are the actual three-dimensional source coordinates used under the
signed integral. Their inverse takes values in the distinguished old section
itself; no inverse, rank, or smoothness of the *orbit projection* is used. -/
theorem the_genuine_regular_positive_material_graph_produces_its_actual_old_section_coordinate_with_the_given_material_writer_as_its_literal_inverse
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
 (x:E)(h:E→ℝ)(G:E→R.sectionSet)(J:OpenPartialHomeomorph (E×ℝ) M)
 (hd:DifferentiableAt ℝ h x)(j₀:(x,h x)∈J.source)
 (forward:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ J (x,h x))
 (backward:ContMDiffAt STModel 𝓘(ℝ,E×ℝ) ∞ J.symm (J (x,h x)))
 (graph:∀ᶠ y in 𝓝 x,J (y,h y)=(G y).val.val):
 ContDiffAt ℝ ∞ h x ∧ ∃c:OpenPartialHomeomorph R.sectionSet E,
  G x∈c.source ∧ x∈c.target ∧ c (G x)=x ∧
  (c:R.sectionSet→E)=(fun p=>(J.symm p.val.val).1) ∧ (c.symm:E→R.sectionSet)=G:=by
 classical
 let z:E×ℝ:=(x,h x)
 let ι:R.sectionSet→M:=fun p=>p.val.val
 have ic:Continuous ι:=continuous_subtype_val.comp continuous_subtype_val
 let s:E→E×ℝ:=fun y=>(y,h y)
 have sc:ContinuousAt s x:=continuousAt_id.prodMk hd.continuousAt
 have jc:ContinuousAt (fun y:E=>J (s y)) x:=
   ContinuousAt.comp (f:=s) (g:=(J:E×ℝ→M)) (x:=x) (J.continuousAt j₀) sc
 have atG:ContinuousAt (fun y:E=>(G y).val.val) x:=jc.congr_of_eventuallyEq (graph.mono (fun _ eq=>eq.symm))
 have atg:ContinuousAt (fun y:E=>(G y).val) x:=
   Topology.IsInducing.subtypeVal.continuousAt_iff.mpr atG
 obtain ⟨sm,d,_,_,_,original,closedGraph⟩:=
   the_true_open_smooth_interior_of_the_original_degree_one_section_pays_the_actual_regular_material_defining_equation_and_its_smooth_old_height_at_every_positive_source_point
    R x h J (fun y=>(G y).val) hd atg j₀ forward backward (graph.mono (fun y eq=>⟨(G y).property,eq⟩))
 let v:R.sectionSet→E:=fun p=>(J.symm (ι p)).1
 let p:=G x
 have jz:J z=ι p:=graph.self_of_nhds
 have inv₀:J.symm (ι p)=z:=jz ▸ J.left_inv j₀
 have tar₀:ι p∈J.target:=jz ▸ J.map_source j₀
 have jb:ContinuousAt (J.symm∘ι) p:=(J.symm.continuousAt tar₀).comp ic.continuousAt
 have jt:Tendsto (J.symm∘ι) (𝓝 p) (𝓝 z):=by simpa only [Function.comp_apply,inv₀] using jb.tendsto
 have vp:v p=x:=congrArg Prod.fst inv₀
 have vc:ContinuousAt v p:=continuous_fst.continuousAt.comp jb
 have vt:Tendsto v (𝓝 p) (𝓝 x):=by simpa only [vp] using vc.tendsto
 have nsrc:∀ᶠ y in 𝓝 x,s y∈J.source:=sc.tendsto.eventually (J.open_source.eventually_mem j₀)
 have ntgt:∀ᶠ u in 𝓝 p,ι u∈J.target:=ic.continuousAt.tendsto.eventually (J.open_target.eventually_mem tar₀)
 have hc0:ContDiffAt ℝ 0 h x:=sm.of_le (by simp)
 have nh:∀ᶠ y in 𝓝 x,ContinuousAt h y:=(hc0.eventually (by simp)).mono (fun _ hy=>hy.continuousAt)
 obtain ⟨U,hU,Uo,Ux⟩:=mem_nhds_iff.mp graph
 have localGraph:∀ᶠ y in 𝓝 x,∀ᶠ t in 𝓝 y,J (t,h t)=(G t).val.val:=
   (Uo.eventually_mem Ux).mono (fun _ hy=>(Uo.eventually_mem hy).mono (fun _ ht=>hU ht))
 have left:∀ᶠ y in 𝓝 x,v (G y)=y ∧ ContinuousAt G y:=by
   filter_upwards [nsrc,nh,graph,localGraph] with y hy hs gt ggn
   have back:J.symm (ι (G y))=s y:=(congrArg J.symm gt).symm.trans (J.left_inv hy)
   refine ⟨congrArg Prod.fst back,?_⟩
   have sy:ContinuousAt s y:=continuousAt_id.prodMk hs
   have w:ContinuousAt (fun t:E=>J (s t)) y:=
     ContinuousAt.comp (f:=s) (g:=(J:E×ℝ→M)) (x:=y) (J.continuousAt hy) sy
   have val:ContinuousAt (fun t:E=>(G t).val.val) y:=w.congr_of_eventuallyEq (ggn.mono (fun _ eq=>eq.symm))
   exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr val)
 have orig:∀ᶠ u:R.sectionSet in 𝓝 p,d (J.symm (ι u))=0:=
   ((continuous_subtype_val:Continuous (Subtype.val:R.sectionSet→H.outside)).continuousAt.tendsto.eventually original).mono (fun u g=>g.mp u.property)
 have right:∀ᶠ u in 𝓝 p,G (v u)=u ∧ ContinuousAt v u:=by
   filter_upwards [orig,jt.eventually closedGraph,ntgt,vt.eventually graph] with u ou eq tu gu
   have pair:(v u,h (v u))=J.symm (ι u):=Prod.ext rfl (eq.mp ou).symm
   have rc:ContinuousAt (J.symm∘ι) u:=(J.symm.continuousAt tu).comp ic.continuousAt
   refine ⟨Subtype.ext (Subtype.ext ?_),continuous_fst.continuousAt.comp rc⟩
   exact gu.symm.trans ((congrArg J pair).trans (J.right_inv tu))
 exact ⟨sm,continuous_germ_inverse_makes_true_open_graph G v x left right⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_regular_positive_material_graph_produces_its_actual_old_section_coordinate_with_the_given_material_writer_as_its_literal_inverse
