import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import TOD4_TOD5_GRAPH_ACTUAL_EVERY_COMPACT_BLOCK_OF_THE_ORIGINAL_ORBIT_SPACE_OWNS_ONE_AFFINE_TEMPORAL_CLOCK_ON_ITS_WHOLE_TRUE_STATIONARY_SATURATION_R8
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M]
variable {C:Type*}[TopologicalSpace C][CompactSpace C][ConnectedSpace C]

/-- C30R, normal boost on a compact genuine angular family. Different bounded
strips are allowed to live at different nonzero radii. The escape estimate
uses the actual DOC affine time; the sign uses the actual affine TEMPORAL
time on the compact projection of a separate finite strip. Neither an angular
fixed point, a periodic angular action nor a preliminary constant boost is used. -/
theorem the_actual_original_compact_stationary_normal_strips_escape_uniformly_in_the_outgoing_logarithmic_direction
    (H:ClassificationInput (M:=M) (S:=S))(x:SpaceModel)(xR:H.R<‖x‖)
    (P:ℝ→C→C)(b:ℝ→C→ℝ)(bc:∀t,Continuous (b t))
    (strip:∀L:ℝ,0<L→∃J:ℝ×C→H.actualOutsideOpen,
      ContinuousOn J (Icc (-L) L ×ˢ univ) ∧
      (∀s y,|b s y|≤L→(J (b s y,P s y)).val=H.flow.eval s (J (0,y)).val) ∧
      ∀y a,a∈Ioo (-L) L→let j:=fun z:ℝ=>(J (z,y)).val
        MDifferentiableAt RModel STModel j a ∧
          FutureCausal H.g H.timeDirection (j a) (mfderiv RModel STModel j a (1:ℝ))):
    ∀A:ℝ,∃T>0,∀s,T≤s→∀y,A<b s y:=by
  classical
  let D:=H.actualOutsideOpen;let Q:=OrbitSpace H.flow H.outside
  letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI :IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  obtain ⟨τ,τs,τa⟩:=H.actualGlobalAffineTime
  obtain ⟨_,_,e,es,ei,_,ef⟩:=H.actualSmoothAffineProduct
  have normEscape(L:ℝ)(hl:0<L):∃T>0,∀t,T≤t→∀y,L < |b t y|:=by
    obtain ⟨J,jc,act,_⟩:=strip L hl
    let K:Set D:=J '' (Icc (-L) L ×ˢ (univ:Set C))
    have ck:IsCompact K:=(isCompact_Icc.prod isCompact_univ).image_of_continuousOn jc
    have v:IsCompact (τ '' K):=ck.image τs.continuous
    obtain ⟨u,hu⟩:=v.bddAbove
    obtain ⟨l,hlo⟩:=v.bddBelow
    refine ⟨|u-l|+1,by positivity,?_⟩
    intro t ht y
    by_contra! h
    have z:(0:ℝ)∈Icc (-L) L:=⟨by linarith,hl.le⟩
    have low:l≤τ (J (0,y)):=hlo ⟨_,⟨(0,y),⟨z,mem_univ y⟩,rfl⟩,rfl⟩
    have high:τ (J (b t y,P t y))≤u:=hu ⟨_,⟨(b t y,P t y),⟨abs_le.mp h,mem_univ _⟩,rfl⟩,rfl⟩
    have phase:J (b t y,P t y)=restrictedOrbitFlow H.flow H.outside (fun a _ hz=>H.outside_stationary a hz) t (J (0,y)):=Subtype.ext (act t y h)
    rw [phase,τa] at high
    linarith [le_abs_self (u-l)]
  have positive(t:ℝ)(ht:0<t):∃y,0<b t y:=by
    obtain ⟨L',hL'⟩:=(isCompact_range ((bc t).abs)).bddAbove
    let L:=|L'|+1
    have Lp:0<L:=by dsimp [L];positivity
    have all(y:C):|b t y|<L:=by
      have bound:|b t y|≤L':=hL' ⟨y,rfl⟩
      dsimp [L];linarith [le_abs_self L']
    obtain ⟨J,jc,act,jets⟩:=strip L Lp
    let E:=Icc (-L) L ×ˢ (univ:Set C)
    have cE:IsCompact E:=isCompact_Icc.prod isCompact_univ
    have zero:(0:ℝ)∈Icc (-L) L:=⟨by linarith,Lp.le⟩
    have nn:E.Nonempty:=⟨(0,Classical.ofNonempty),zero,mem_univ _⟩
    let K:Set Q:=(fun p:D=>(e p).2) '' (J '' E)
    have kc:IsCompact K:=(cE.image_of_continuousOn jc).image es.continuous.snd
    have kn:K.Nonempty:=(nn.image J).image _
    obtain ⟨O,u,_,ko,us,ua,future⟩:=H.actualGraph_every_original_compact_orbit_block_supplies_one_affine_temporal_clock_on_its_true_saturation x xR e es ei ef K kc kn
    let U:=fun z:ℝ×C=>u (J z).val
    have uc:ContinuousOn U E:=by
      have uD:Continuous (fun p:D=>u p.val):=continuousOn_iff_continuous_restrict.mp us.continuousOn
      exact uD.comp_continuousOn jc
    have mon(y:C):StrictMonoOn (fun a:ℝ=>U (a,y)) (Icc (-L) L):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact uc.comp (continuous_id.prodMk continuous_const).continuousOn (fun a ha=>⟨ha,mem_univ y⟩)
      · intro a ha
        have mid:a∈Ioo (-L) L:=by simpa only [interior_Icc] using ha
        let j:=fun z:ℝ=>(J (z,y)).val
        obtain ⟨jd,jf⟩:=jets y a mid
        have haq:(e (J (a,y))).2∈O:=ko ⟨_,⟨(a,y),⟨Ioo_subset_Icc_self mid,mem_univ y⟩,rfl⟩,rfl⟩
        have v:=future (J (a,y)) haq (mfderiv RModel STModel j a (1:ℝ)) jf
        have ud:MDifferentiableAt STModel RModel u (j a):=((us _ (J (a,y)).property).contMDiffAt (H.actualOutside_isOpen.mem_nhds (J (a,y)).property)).mdifferentiableAt (by simp)
        have eq:=mfderiv_comp_apply a ud jd (1:ℝ)
        change (0:ℝ)<(mfderiv STModel RModel u (j a) (mfderiv RModel STModel j a (1:ℝ)):ℝ) at v
        have eqR:(mfderiv RModel RModel (u∘j) a (1:ℝ):ℝ)=(mfderiv STModel RModel u (j a) (mfderiv RModel STModel j a (1:ℝ)):ℝ):=eq
        have read:deriv (u∘j) a=(mfderiv RModel RModel (u∘j) a (1:ℝ):ℝ):=by
          rw [mfderiv_eq_fderiv];rfl
        exact (read.trans eqR).symm ▸ v
    have bases:Continuous (fun y:C=>U (0,y)):=by
      rw [←continuousOn_univ]
      exact uc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _=>⟨zero,mem_univ y⟩)
    obtain ⟨m,_,mm⟩:=isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set C).Nonempty) bases.continuousOn
    by_contra! neg
    have edge:b t m∈Icc (-L) L:=abs_le.mp (all m).le
    have near:= (mon (P t m)).monotoneOn edge zero (neg m)
    have c:U (b t m,P t m)=t+U (0,m):=by
      change u (J (b t m,P t m)).val=t+u (J (0,m)).val
      rw [act t m (all m).le,ua]
    have mx:U (0,P t m)≤U (0,m):=mm (mem_univ _)
    rw [c] at near
    linarith
  intro A
  let L:=|A|+1
  have Lp:0<L:=by dsimp [L];positivity
  obtain ⟨T,Tp,Tg⟩:=normEscape L Lp
  refine ⟨T,Tp,?_⟩
  intro s hs y
  obtain ⟨z,zp⟩:=positive s (Tp.trans_le hs)
  have all:=Tg s hs
  have bypos:0<b s y:=by
    by_contra! neg
    obtain ⟨w,hw⟩:=intermediate_value_univ y z (bc s) (show (0:ℝ)∈Icc (b s y) (b s z) from ⟨neg,zp.le⟩)
    have bad:=all w
    rw [hw,abs_zero] at bad
    linarith
  have v:=all y
  rw [abs_of_pos bypos] at v
  dsimp [L] at v
  linarith [le_abs_self A]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_compact_stationary_normal_strips_escape_uniformly_in_the_outgoing_logarithmic_direction
