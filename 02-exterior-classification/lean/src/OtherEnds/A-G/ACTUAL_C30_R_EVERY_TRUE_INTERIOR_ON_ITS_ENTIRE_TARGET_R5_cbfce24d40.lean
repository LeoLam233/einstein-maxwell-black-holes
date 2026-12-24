import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_ZERO_GRAPH_GERM_IN_A_PHYSICAL_TIME_ROOM_HAS_ITS_OWN_OPEN_CHART_ON_THE_SECTION_SUBSPACE_WITH_THE_ORIGINAL_PROJECTION_TO_THE_THREE_SPATIAL_COORDINATES_R4
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_INTERIOR_WRITTEN_SECTION_GERM_SURVIVES_TAKING_ITS_DISTINGUISHED_COMPONENT_R4
import TOD4_TOD5_S1_ACTUAL_ACTUAL_NATIVE_INVERTIBLE_JET_OF_THE_THICKENED_PROJECTION_PAYS_A_REAL_PHYSICAL_LOCAL_INVERSE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
/-- These are the true source charts for the signed proper projection. In particular
the rank statement is about inclusion into physical space-time, *not* about the
three-dimensional map to the stationary quotient. The target is the genuine
open subset of coordinate parameters on the very same distinguished component. -/
theorem actualInteriorWrittenSectionGerm_owns_a_whole_intrinsic_open_subspace_chart_whose_true_physical_writer_is_immersed_and_whose_inverse_is_an_ambient_smooth_function
    {H:ClassificationInput (M:=M) (S:=S)}{G:Set H.outside}(p:G)
    (germ:ActualS1InteriorWrittenSectionGerm H G p.val):
    ∃(c:OpenPartialHomeomorph G SpaceModel)(m:M)(read:M→SpaceModel)(j:SpaceModel→M),
       let e:=extChartAt STModel m
       p∈c.source∧(∀v:G,c v=read v.val.val)∧
       (∀v∈c.source,v.val.val∈e.source ∧ ContMDiffAt STModel CutModel ∞ read v.val.val)∧
       ∀y∈c.target,(c.symm y).val.val=j y ∧ j y∈e.source ∧ ContMDiffAt CutModel STModel ∞ j y ∧
         Injective (fderiv ℝ (e∘j) y)∧
         (read∘j)=ᶠ[𝓝 y] id:=by
  classical
  obtain ⟨m,F,U,V,D,h,ps,pt,uo,pu,uf,su,vo,pv,vf,sv,do',pd,hs,_,old⟩:=germ
  let _ : Nonempty H.outside:=⟨p.val⟩
  let e:=actualS1PhysicalOpenExtendedChart m
  let o:=H.actualOutside_isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:H.outside→M)
  let C:=o.trans (e.trans F.symm)
  have oval(v:H.outside):o v=v.val:=congr_fun (H.actualOutside_isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply (Subtype.val:H.outside→M)) v
  have wC(v:H.outside):C v=F.symm (e v.val):=congrArg (fun x=>F.symm (e x)) (oval v)
  let W:=C.source∩C ⁻¹' (U∩V)
  have wo:IsOpen W:=C.continuousOn.isOpen_inter_preimage C.open_source (uo.inter vo)
  let P:=C.restrOpen W wo
  have pC:p.val∈C.source:=by
    change p.val∈o.source ∧ o p.val∈e.source ∧ e (o p.val)∈F.target
    rw [oval];exact ⟨mem_univ _,ps,pt⟩
  have pP:p.val∈P.source:=by
    refine ⟨pC,pC,?_⟩
    change C p.val∈U∩V
    rw [wC];exact ⟨pu,pv⟩
  have d0:(P p.val).2∈D:=by change (C p.val).2∈D;rw [wC];exact pd
  have law:∀ᶠ x in 𝓝 p.val,x∈G↔(P x).1=h (P x).2:=by
    filter_upwards [old] with x eq
    change x∈G↔(C x).1=h (C x).2
    rw [wC];exact eq
  obtain ⟨A,ain,readA,inside,backA⟩:=originalSection_a_true_local_graph_equality_constructs_a_real_open_chart_of_the_section_with_its_genuine_ambient_readers G p P pP h D do' d0 hs.continuousOn law
  let J:=fun y:SpaceModel=>(h y,y)
  let z:=fun y:SpaceModel=>F (J y)
  let j:=fun y:SpaceModel=>e.symm (z y)
  let r:=fun a:M=>(F.symm (e a)).2
  have decode(v:G)(hv:v∈A.source):v.val.val∈e.source ∧ e v.val.val∈F.target ∧ F.symm (e v.val.val)∈U∩V:=by
    have i:=inside v hv
    have a:v.val∈C.source:=i.1
    have b:C v.val∈U∩V:=i.2.2
    change v.val∈o.source∧o v.val∈e.source∧e (o v.val)∈F.target at a
    rw [oval] at a
    exact ⟨a.2.1,a.2.2,wC v.val ▸ b⟩
  have ir(v:G)(hv:v∈A.source):ContMDiffAt STModel CutModel ∞ r v.val.val:=by
    obtain ⟨de,dt,_,vV⟩:=decode v hv
    have mem:e v.val.val∈F '' V:=⟨F.symm (e v.val.val),vV,F.right_inv dt⟩
    have s:ContDiffAt ℝ ∞ (fun w:SpaceTimeModel=>(F.symm w).2) (e v.val.val):=
      (sv.contDiffAt ((F.isOpen_image_of_subset_source vo vf).mem_nhds mem)).snd
    have dex:v.val.val∈(extChartAt STModel m).source:=de
    have ce:ContMDiffAt STModel STModel ∞ e v.val.val:=contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using dex)
    exact (contMDiffAt_iff_contDiffAt.mpr s).comp _ ce
  refine ⟨A,m,r,j,ain,fun v=>(readA v).trans (congrArg Prod.snd (wC v.val)),fun v hv=>⟨(decode v hv).1,ir v hv⟩,?_⟩
  intro y hy
  let v:=A.symm y
  have va:v∈A.source:=A.map_target hy
  obtain ⟨ye,yf,readv⟩:=backA y hy
  have Cv:C v.val=J y:=by
    change P v.val=J y
    rw [readv];exact P.right_inv yf
  have FV:F.symm (e v.val.val)=J y:=(wC v.val).symm.trans Cv
  obtain ⟨ve,vt,UV⟩:=decode v va
  have fy:z y=e v.val.val:=by change F (J y)=e v.val.val;rw [←FV,F.right_inv vt]
  have vj:v.val.val=j y:=by change _=e.symm (z y);rw [fy,e.left_inv ve]
  have ezt:z y∈e.target:=fy.symm ▸ e.map_source ve
  have ju:J y∈U:=FV ▸ UV.1
  have ji:ContDiffAt ℝ ∞ J y:=(hs.contDiffAt (do'.mem_nhds ye)).prodMk contDiffAt_id
  have zs:ContDiffAt ℝ ∞ z y:=(su.contDiffAt (uo.mem_nhds ju)).comp y ji
  have js:ContMDiffAt CutModel STModel ∞ j y:=
    ((contMDiffOn_extChartAt_symm m).contMDiffAt (e.open_target.mem_nhds ezt)).comp y (contMDiffAt_iff_contDiffAt.mpr zs)
  have ej:e∘j=ᶠ[𝓝 y] z:=by
    filter_upwards [zs.continuousAt.tendsto.eventually (e.open_target.eventually_mem ezt)] with w wh
    exact e.right_inv wh
  have identity:(r∘j)=ᶠ[𝓝 y] id:=by
    filter_upwards [ej,ji.continuousAt.tendsto.eventually (uo.eventually_mem ju)] with w ew jwu
    change (F.symm (e (j w))).2=w
    rw [show e (j w)=F (J w) from ew,F.left_inv (uf jwu)]
  have ss:ContDiffAt ℝ ∞ (fun w:SpaceTimeModel=>(F.symm w).2) (z y):=by
    rw [fy]
    exact (sv.contDiffAt ((F.isOpen_image_of_subset_source vo vf).mem_nhds ⟨F.symm (e v.val.val),UV.2,F.right_inv vt⟩)).snd
  let R:=fun w:SpaceTimeModel=>(F.symm w).2
  have eq:R∘z=ᶠ[𝓝 y] id:=by
    filter_upwards [ji.continuousAt.tendsto.eventually (uo.eventually_mem ju)] with w hw
    exact congrArg Prod.snd (F.left_inv (uf hw))
  have rank:Injective (fderiv ℝ z y):=by
    have d: (fderiv ℝ R (z y)).comp (fderiv ℝ z y)=ContinuousLinearMap.id ℝ SpaceModel:=by
      rw [←fderiv_comp y (ss.differentiableAt (by simp)) (zs.differentiableAt (by simp)),eq.fderiv_eq,fderiv_id]
    intro a b ab
    have t:=congrArg (fderiv ℝ R (z y)) ab
    change ((fderiv ℝ R (z y)).comp (fderiv ℝ z y)) a=((fderiv ℝ R (z y)).comp (fderiv ℝ z y)) b at t
    rwa [d] at t
  have sameDer:fderiv ℝ (e∘j) y=fderiv ℝ z y:=ej.fderiv_eq
  exact ⟨vj,vj ▸ ve,js,sameDer.symm ▸ rank,identity⟩
end
end EMClassification
#print axioms EMClassification.actualInteriorWrittenSectionGerm_owns_a_whole_intrinsic_open_subspace_chart_whose_true_physical_writer_is_immersed_and_whose_inverse_is_an_ambient_smooth_function
