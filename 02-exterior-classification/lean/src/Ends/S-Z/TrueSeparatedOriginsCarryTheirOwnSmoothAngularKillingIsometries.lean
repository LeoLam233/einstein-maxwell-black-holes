import C30RSeatEndsEveryTrueSeparatedBifurcationPointOwnsItsPhysicalSmoothScreen
import C30RSeatEndsOriginalOriginAtlas
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_ORDINARY_FINITE_COMPONENT_USES_ITS_OWN_UNMODIFIED_TWO_REAL_ANGLE_COORDINATES_TO_ASSEMBLE_THE_NATIVE_SMOOTH_MANIFOLD_STRUCTURE
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- On the actual separated bifurcation locus the physical flow itself
gives a smooth angular action by isometries of the positive induced
metric. There is no preliminary identification of an angular sphere,
no periodic label flow assumption and no use of a maximal slice. -/
theorem the_original_separated_bifurcation_origins_have_their_own_smooth_two_dimensional_structure_and_the_actual_stationary_flow_acts_smoothly_by_isometries_of_their_true_induced_metric
    (H:ClassificationInput (M:=M) (S:=S)):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun l:X=>l.val.point
    let I:=𝓘(ℝ,ℝ×ℝ);let P:=H.originalDoubleKillingLabel
    ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
      let γ:=fun x:X=>fun v w:ℝ×ℝ=>H.g (q x) (mfderiv I STModel q x v) (mfderiv I STModel q x w)
      IsManifold I ∞ X ∧ ContMDiff I STModel ∞ q ∧
        (∀x v,v≠0→0<γ x v v) ∧ ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>P z.1 z.2) ∧
        (∀s x,q (P s x)=H.flow.eval s (q x)) ∧
        ∀s x v w,γ (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x w)=γ x v w:=by
  classical
  intro X q I P
  choose e r center _ reads writers using the_full_true_separated_bifurcation_surface_has_centered_smooth_physical_screen_rooms_with_the_actual_ambient_angle_reader_and_the_induced_positive_screen_metric H
  obtain ⟨ch,man,_,selected⟩:=the_native_unmodified_two_real_angle_readers_of_the_true_ordinary_finite_edge_component_give_a_manifold_structure_from_their_true_overlap_germs e (fun x=>⟨x,center x⟩) (by
    intro i j y hy
    have v:y∈(e i).target:=hy.1
    have z:(e i).symm y∈(e j).source:=hy.2
    let f:=r j∘(q∘(e i).symm)
    have near:∀ᶠ a in 𝓝 y,(e i).symm a∈(e j).source:=( (e i).symm.continuousAt v).eventually ((e j).open_source.mem_nhds z)
    exact ⟨f,near.mono (fun _ hit=>(reads j _ hit).1),contMDiffAt_iff_contDiffAt.mp ((reads j _ z).2.comp y (writers i y v).1)⟩)
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  letI :IsManifold I ∞ X:=man
  have coords(x:X):∃i,x∈(e i).source ∧ ContMDiffAt I I ∞ (e i) x ∧ ContMDiffAt I I ∞ (e i).symm (e i x):=by
    obtain ⟨mem,i,eq⟩:=selected x
    let c:=chartAt (ℝ×ℝ) x
    have hi:x∈(e i).source:=eq ▸ mem
    refine ⟨i,hi,?_,?_⟩
    · rw [←eq]
      exact (contMDiffOn_chart (I:=I) (x:=x)).contMDiffAt (c.open_source.mem_nhds mem)
    · rw [←eq]
      exact (contMDiffOn_chart_symm (I:=I) (x:=x)).contMDiffAt (c.open_target.mem_nhds (c.map_source mem))
  have qs:ContMDiff I STModel ∞ q:=by
    intro x
    obtain ⟨i,mem,ee,_⟩:=coords x
    have z:q=ᶠ[𝓝 x] (q∘(e i).symm)∘e i:=((e i).open_source.eventually_mem mem).mono (fun w h=>congrArg q ((e i).left_inv h).symm)
    exact ((writers i _ ((e i).map_source mem)).1.comp x ee).congr_of_eventuallyEq z
  have pos(x:X)(v:ℝ×ℝ)(nv:v≠0):0<H.g (q x) (mfderiv I STModel q x v) (mfderiv I STModel q x v):=by
    obtain ⟨i,h,ee,ss⟩:=coords x
    let c:=e i;let y:=c x
    have left:c.symm y=x:=c.left_inv h
    have src:y∈c.target:=c.map_source h
    have window:c.symm∘c=ᶠ[𝓝 x] id:=(c.open_source.eventually_mem h).mono (fun z hz=>c.left_inv hz)
    have inv:mfderiv I I c.symm y (mfderiv I I c x v)=v:=by
      have m:(mfderiv I I (c.symm∘c) x v:ℝ×ℝ)=(mfderiv I I (id:X→X) x v:ℝ×ℝ):=congrArg (fun D:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)=>D v) window.mfderiv_eq
      have n:(mfderiv I I (id:X→X) x v:ℝ×ℝ)=v:=by rw [mfderiv_id];rfl
      exact (mfderiv_comp_apply x (ss.mdifferentiableAt (by simp)) (ee.mdifferentiableAt (by simp)) (v:TangentSpace I x)).symm.trans (m.trans n)
    have live:mfderiv I I c x v≠0:=fun no=>nv (by rw [←inv,no,map_zero];rfl)
    have f:(q∘c.symm)∘c=ᶠ[𝓝 x] q:=window.mono (fun m hm=>congrArg q hm)
    have chain:mfderiv I STModel (q∘c.symm) y (mfderiv I I c x v)=mfderiv I STModel q x v:=by
      have m:(mfderiv I STModel ((q∘c.symm)∘c) x v:SpaceTimeModel)=(mfderiv I STModel q x v:SpaceTimeModel):=congrArg (fun D:(ℝ×ℝ)→L[ℝ]SpaceTimeModel=>D v) f.mfderiv_eq
      exact (mfderiv_comp_apply x ((writers i _ src).1.mdifferentiableAt (by simp)) (ee.mdifferentiableAt (by simp)) (v:TangentSpace I x)).symm.trans m
    have p:=(writers i _ src).2 (mfderiv I I c x v) live
    change 0<H.g (q (c.symm y)) _ _ at p
    rw [chain,left] at p
    exact p
  obtain ⟨pc,_,_,phys⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  let L:=fun z:ℝ×X=>P z.1 z.2
  let φ:=fun z:ℝ×X=>H.flow.eval z.1 (q z.2)
  have φs:ContMDiff (RModel.prod I) STModel ∞ φ:=H.flow_smooth.comp (contMDiff_fst.prodMk (qs.comp contMDiff_snd))
  have fx(z:ℝ×X):q (L z)=φ z:=phys z.1 z.2
  have act:ContMDiff (RModel.prod I) I ∞ L:=by
    intro z
    obtain ⟨i,hit,_,back⟩:=coords (L z)
    have n:∀ᶠ v in 𝓝 z,L v∈(e i).source:=pc.continuousAt.eventually ((e i).open_source.mem_nhds hit)
    have germ:L=ᶠ[𝓝 z] (e i).symm∘((r i)∘φ):=by
      filter_upwards [n] with v hv
      change L v=(e i).symm (r i (φ v));rw [←fx,←(reads i _ hv).1];exact ((e i).left_inv hv).symm
    have d:ContMDiffAt STModel I ∞ (r i) (φ z):=fx z ▸ (reads i _ hit).2
    have v:e i (L z)=r i (φ z):=(reads i _ hit).1.trans (congrArg (r i) (fx z))
    exact ((show ContMDiffAt I I ∞ (e i).symm (r i (φ z)) from v ▸ back).comp z (d.comp z (φs z))).congr_of_eventuallyEq germ
  refine ⟨ch,man,qs,pos,act,phys,?_⟩
  intro s x v w
  have ps:ContMDiff I I ∞ (P s):=act.comp (contMDiff_const.prodMk contMDiff_id)
  have fs:ContMDiff STModel STModel ∞ (H.flow.eval s):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have eq:q∘P s=(H.flow.eval s)∘q:=funext (phys s)
  have dx(z:ℝ×ℝ):mfderiv I STModel q (P s x) (mfderiv I I (P s) x z)=H.framePush s (q x) (mfderiv I STModel q x z):=by
    have m:(mfderiv I STModel (q∘P s) x z:SpaceTimeModel)=(mfderiv I STModel ((H.flow.eval s)∘q) x z:SpaceTimeModel):=congrArg (fun F:X→M=>(mfderiv I STModel F x (z:TangentSpace I x):SpaceTimeModel)) eq
    exact (mfderiv_comp_apply x ((qs _).mdifferentiableAt (by simp)) ((ps _).mdifferentiableAt (by simp)) (z:TangentSpace I x)).symm.trans (m.trans (mfderiv_comp_apply x ((fs _).mdifferentiableAt (by simp)) ((qs _).mdifferentiableAt (by simp)) (z:TangentSpace I x)))
  change H.g (q (P s x)) _ _=_
  have loc:q (P s x)=H.flow.eval s (q x):=phys s x
  calc
    _=H.g (q (P s x)) (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w)):=congrArg₂ (fun a b:SpaceTimeModel=>H.g (q (P s x)) a b) (dx v) (dx w)
    _=H.g (H.flow.eval s (q x)) (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w)):=congrArg (fun m:M=>H.g m (H.framePush s (q x) (mfderiv I STModel q x v)) (H.framePush s (q x) (mfderiv I STModel q x w))) loc
    _=_:=((H.metric_stationary s).2 _ _ _).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_separated_bifurcation_origins_have_their_own_smooth_two_dimensional_structure_and_the_actual_stationary_flow_acts_smoothly_by_isometries_of_their_true_induced_metric
