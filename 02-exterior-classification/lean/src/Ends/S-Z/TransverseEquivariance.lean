import C30RSeatEndsTrueTransverseTimeNormal
import C30RSeatEndsPhysicalTimeParametrization
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- Actual stationary transport of the whole transverse null, in the
unbounded original clock with its own moving angles. Differentiating the
actual spacetime identity transports the time column and the whole screen;
using the inverse angular map pays surjectivity of the transmitted screen,
so no separate equivariance hypothesis for the normal is needed. -/
theorem genuine_stationary_spacetime_time_translation_and_angular_motion_transport_the_whole_unique_transverse_light_normal_of_the_true_clock_cuts
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(P:ℝ→C→C)(V:ℝ×C→M)(e:ℝ→ℝ)
    (γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)(idP:∀y,P 0 y=y)(grp:∀s t y,P (s+t) y=P s (P t y)):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
    let Z:=fun s (w:ℝ×C)=>(w.1+s,P s w.2)
    (∀s,ContMDiff I I ∞ (P s))→ContMDiff A STModel ∞ V→
    (∀s w,V (Z s w)=H.flow.eval (e s) (V w))→
    (∀w,∀a b:ℝ×(ℝ×ℝ),H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀y v,v≠0→0<γ y v v)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    ∃N:(w:ℝ×C)→TVec (V w),
     (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀v:ℝ×ℝ,H.g (V w) (D w (0,v)) (N w)=0) ∧
       H.g (V w) (N w) (N w)=0 ∧ 0<H.g (V w) (N w) (H.timeDirection (V w)) ∧
       ∀n:TVec (V w), H.g (V w) (D w (1,0)) n=1→(∀v:ℝ×ℝ,H.g (V w) (D w (0,v)) n=0)→H.g (V w) n n=0→n=N w) ∧
      ∀s w,H.stationaryPhase (e s) (V w,N w)=(V (Z s w),N (Z s w)):=by
  classical
  intro I A D Z smooth sk equiv gram pos future
  choose N normal using (fun w=>the_true_spacetime_time_column_and_its_entire_positive_two_screen_specify_exactly_one_outward_null_on_the_actual_source_and_its_two_sided_choice_of_labels
    H (V w) (D w) (γ w.2) (gram w) (pos w.2) (future w))
  refine ⟨N,normal,?_⟩
  intro s w
  let φ:=H.flow.eval (e s);let F:=mfderiv STModel STModel φ (V w)
  have es:ContMDiff STModel STModel ∞ φ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have add:ContMDiff A RModel ∞ (fun z:ℝ×C=>z.1+s):=contMDiff_fst.add contMDiff_const
  have ang:ContMDiff A I ∞ (fun z:ℝ×C=>P s z.2):=(smooth s).comp contMDiff_snd
  have dif:ContMDiff A A ∞ (Z s):=add.prodMk ang
  let B:=mfderiv I I (P s) w.2
  have dz(a:ℝ)(v:ℝ×ℝ):mfderiv A A (Z s) w (a,v)=(a,B v):=by
    change mfderiv A A (fun z:ℝ×C=>(z.1+s,P s z.2)) w (a,v)=(a,B v)
    rw [mfderiv_prodMk (add.mdifferentiable (by decide) w) (ang.mdifferentiable (by decide) w)]
    have ad:mfderiv A RModel (fun z:ℝ×C=>z.1+s) w (a,v)=a:=by
      have eq:=mfderiv_add (I:=A) (z:=w) (f:=(Prod.fst:ℝ×C→ℝ)) (g:=(fun _:ℝ×C=>s)) mdifferentiableAt_fst mdifferentiableAt_const
      let lhs:ℝ:=mfderiv A RModel (fun z:ℝ×C=>z.1+s) w (a,v)
      let r₁:ℝ:=mfderiv A RModel (Prod.fst:ℝ×C→ℝ) w (a,v)
      let r₂:ℝ:=mfderiv A RModel (fun _:ℝ×C=>s) w (a,v)
      have val:lhs=r₁+r₂:=DFunLike.congr_fun eq (a,v)
      have f:r₁=a:=by dsimp only [r₁];rw [mfderiv_fst];rfl
      have z:r₂=0:=by dsimp only [r₂];rw [mfderiv_const];rfl
      exact val.trans (by rw [f,z,add_zero])
    have b:=mfderiv_comp_apply (I:=A) (I':=I) (I'':=I) (f:=(Prod.snd:ℝ×C→C)) (g:=P s) w ((smooth s).mdifferentiable (by decide) w.2) (mdifferentiableAt_snd (I:=RModel) (I':=I) (x:=w)) (a,v)
    rw [mfderiv_snd] at b
    exact Prod.ext ad b
  have zr:V ∘ Z s=φ∘V:=funext (equiv s)
  have chain (a:ℝ)(v:ℝ×ℝ):D (Z s w) (a,B v)=F (D w (a,v)):=by
    have dz':=mfderiv_comp_apply w (sk.mdifferentiable (by decide) _) (dif.mdifferentiable (by decide) w) (a,v)
    have dφ:=mfderiv_comp_apply w (es.mdifferentiable (by decide) _) (sk.mdifferentiable (by decide) w) (a,v)
    rw [zr] at dz';rw [dz] at dz'
    exact dz'.symm.trans dφ
  have tcol:D (Z s w) (1,0)=F (D w (1,0)):=by
    have eq:(B (0:ℝ×ℝ):ℝ×ℝ)=0:=B.map_zero
    exact (congrArg (fun x:ℝ×ℝ=>D (Z s w) ((1:ℝ),x)) eq).symm.trans (chain 1 0)
  have inv:RightInverse (P (-s)) (P s):=fun y=>by rw [←grp,add_neg_cancel,idP]
  have onto:Surjective B:=by
    intro u
    let y:=P s w.2
    let j:=P (-s)
    have b:j y=w.2:=by change P (-s) (P s w.2)=w.2;rw [←grp,neg_add_cancel,idP]
    let C':=mfderiv I I j y
    refine ⟨C' u,?_⟩
    have eq:(P s)∘j=id:=funext inv
    have k:=mfderiv_comp_apply y ((smooth s).mdifferentiable (by decide) _) ((smooth (-s)).mdifferentiable (by decide) y) u
    rw [eq,mfderiv_id] at k
    have k':mfderiv I I (P s) (j y) (C' u)=u:=k.symm
    change mfderiv I I (P s) w.2 (C' u)=u
    rw [←b];exact k'
  have isom(v u:SpaceTimeModel):H.g (V (Z s w)) (F v) (F u)=H.g (V w) v u:=by
    rw [equiv];exact ((H.metric_stationary (e s)).2 (V w) v u).symm
  have norm:=normal w
  have same:= (normal (Z s w)).2.2.2.2 (F (N w))
  refine Prod.ext (equiv s w).symm (same ?_ ?_ ?_)
  · exact (congrArg (fun x:SpaceTimeModel=> H.g (V (Z s w)) x (F (N w))) tcol).trans ((isom (D w (1,0)) (N w)).trans norm.1)
  · intro u;obtain ⟨v,hv⟩:=onto u
    subst u
    exact (congrArg (fun x:SpaceTimeModel=>H.g (V (Z s w)) x (F (N w))) (chain 0 v)).trans ((isom (D w (0,v)) (N w)).trans (norm.2.1 v))
  · exact (isom (N w) (N w)).trans norm.2.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.genuine_stationary_spacetime_time_translation_and_angular_motion_transport_the_whole_unique_transverse_light_normal_of_the_true_clock_cuts