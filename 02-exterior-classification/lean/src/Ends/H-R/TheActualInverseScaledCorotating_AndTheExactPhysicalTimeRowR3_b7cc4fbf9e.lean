import C30RSeatEndsTheGenuineScaledChargedExtremeEndHasAnExplicitInverseInEachInstalledSignedSwitchChartAndReadsTheSamePhysicalEventOnItsWholePositiveRatioWindowR3
import integration_tod3.StationaryActualTimeChartBasis

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

private theorem trueAngularChange
    (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
    (a b:OpenPartialHomeomorph C Ω)
    (as':ContMDiffOn PC PC ∞ a.symm a.target)(bs:ContMDiffOn PC PC ∞ b b.source)
    (m:ℝ)(v:ℝ×Ω)(va:v.2∈a.target)(vb:P.eval (m*v.1) (a.symm v.2)∈b.source):
    ContDiffAt ℝ ∞ (fun w:ℝ×Ω=>b (P.eval (m*w.1) (a.symm w.2))) v:=by
  let D:=𝓘(ℝ,ℝ×Ω)
  have time:ContMDiffAt D RModel ∞ (fun w:ℝ×Ω=>m*w.1) v:=(contDiff_const.mul contDiff_fst).contDiffAt.contMDiffAt
  have ang:ContMDiffAt D PC ∞ (fun w:ℝ×Ω=>a.symm w.2) v:=
    (as'.contMDiffAt (a.open_target.mem_nhds va)).comp v contDiff_snd.contDiffAt.contMDiffAt
  have act:= (flow (m*v.1,a.symm v.2)).comp v (time.prodMk ang)
  exact ((bs.contMDiffAt (b.open_source.mem_nhds vb)).comp v act).contDiffAt

/-- On the *actual* old angular chart and the actual `chartAt` of the
launch, the huge inverse motion is a local diffeomorphism at every real
time. The original time row contains no angular or radial column. The
assertion has no upper bound on the old time and uses no uniform
estimate on derivatives of that possibly very long flow. -/
theorem the_true_inverse_material_chart_of_the_extreme_signed_switch_has_a_smooth_physical_inverse_and_exactly_the_required_nonsingular_temporal_coframe
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(σ side g ε:ℝ)
    (sign:σ^2=1)(sideN:side≠0)(gap:g≠0)(ep:ε≠0)(P:StationaryFlow C)
    (flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
    (θ:OpenPartialHomeomorph C Ω)(fw:ContMDiffOn PC PC ∞ θ θ.source)(bw:ContMDiffOn PC PC ∞ θ.symm θ.target)
    (k:C)(z:E):
    let R:=c30rTod5CanonicalTravelSlots
    let a:=R z
    let t:=σ*a.1/ε
    let y:=P.eval (-(σ*t)) ((chartAt Ω k).symm a.2.2)
    let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P θ k
    a.2.2∈(chartAt Ω k).target→y∈θ.source→
      ContDiffAt ℝ ∞ h z ∧ IsUnit (actualChartJacobian h z).det ∧
      actualChartJacobian h z 0 0=σ/ε ∧ ∀i:Ix3,actualChartJacobian h z 0 i.succ=0:=by
  intro R a t y h az ay
  let c:=chartAt Ω k
  let S:=c30rTod5AbsoluteStationarySignedTravelSlots L
  let α:=σ/ε
  let K:=side*g*ε
  have sn:σ≠0:=by intro hz;rw [hz] at sign;norm_num at sign
  have an:α≠0:=div_ne_zero sn ep
  have kn:K≠0:=mul_ne_zero (mul_ne_zero sideN gap) ep
  let H:(ℝ×ℝ×Ω)→ℝ×ℝ×Ω:=fun u=>(α*u.1,K*(u.2.1-1/4),θ (P.eval ((-(σ*α))*u.1) (c.symm u.2.2)))
  let G:(ℝ×ℝ×Ω)→ℝ×ℝ×Ω:=fun u=>(u.1/α,u.2.1/K+1/4,c (P.eval (σ*u.1) (θ.symm u.2.2)))
  have repr:h=S.symm∘H∘R:=by
    funext w
    change actualAxisRepack.symm (_,L (_,θ (P.eval _ _))) = actualAxisRepack.symm (_,L (_,θ (P.eval _ _)))
    congr 1
    have et:σ*(R w).1/ε=α*(R w).1:=by dsimp only [α];ring
    rw [et]
    ring_nf
    rfl
  have sy:y=P.eval ((-(σ*α))*a.1) (c.symm a.2.2):=by
    dsimp only [y,t,α,c]
    congr 1 <;> ring
  have cy:=c.map_target az
  have back:P.eval (σ*(α*a.1)) y=c.symm a.2.2:=by
    rw [sy,show -(σ*α)*a.1=-(σ*(α*a.1)) by ring,←P.add,add_neg_cancel,P.zero]
  let pr:ℝ×ℝ×Ω→ℝ×Ω:=fun u=>(u.1,u.2.2)
  have spr:ContDiff ℝ ∞ pr:=contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have ah:=trueAngularChange P flow c θ (contMDiffOn_chart_symm (I:=PC) (x:=k)) fw (-(σ*α)) (pr a) az (sy ▸ ay)
  have hs:ContDiffAt ℝ ∞ H a:=(contDiff_const.mul contDiff_fst).contDiffAt.prodMk
    (((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).contDiffAt).prodMk (ah.comp a spr.contDiffAt))
  have hθ:θ.symm (H a).2.2=y:=by change θ.symm (θ _) = y;rw [←sy,θ.left_inv ay]
  have ag:=trueAngularChange P flow θ c bw (contMDiffOn_chart (I:=PC) (x:=k)) σ (pr (H a)) (by change θ _∈θ.target;rw [←sy];exact θ.map_source ay)
      (by change P.eval (σ*(α*a.1)) (θ.symm (H a).2.2)∈c.source;rw [hθ,back];exact cy)
  have gs:ContDiffAt ℝ ∞ G (H a):=(contDiff_fst.div_const α).contDiffAt.prodMk
    ((((contDiff_fst.comp contDiff_snd).div_const K).add contDiff_const).contDiffAt.prodMk (ag.comp (H a) spr.contDiffAt))
  have hh:ContDiffAt ℝ ∞ h z:=by rw [repr];exact S.symm.contDiff.contDiffAt.comp z (hs.comp z R.contDiff.contDiffAt)
  let ginv:=R.symm∘G∘S
  have sh:S (h z)=H a:=by rw [repr];exact S.apply_symm_apply _
  have gg:ContDiffAt ℝ ∞ ginv (h z):=R.symm.contDiff.contDiffAt.comp _ ((sh.symm ▸ gs).comp _ S.contDiff.contDiffAt)
  have ct:ContinuousAt (fun v:ℝ×ℝ×Ω=>(-(σ*α))*v.1) a:=continuousAt_const.mul continuous_fst.continuousAt
  have ca:ContinuousAt (fun v:ℝ×ℝ×Ω=>c.symm v.2.2) a:=by
    have proj:ContinuousAt (fun v:ℝ×ℝ×Ω=>v.2.2) a:=(continuous_snd.comp continuous_snd).continuousAt
    exact (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds az)).comp (f:=fun v:ℝ×ℝ×Ω=>v.2.2) proj
  have ycont:ContinuousAt (fun v:ℝ×ℝ×Ω=>P.eval ((-(σ*α))*v.1) (c.symm v.2.2)) a:=
    (flow.continuous.continuousAt : ContinuousAt (fun v:ℝ×C=>P.eval v.1 v.2) ((-(σ*α))*a.1,c.symm a.2.2)).comp (f:=fun v:ℝ×ℝ×Ω=>((-(σ*α))*v.1,c.symm v.2.2)) (ct.prodMk ca)
  have near₁:∀ᶠ v in 𝓝 a,v.2.2∈c.target:= (continuous_snd.comp continuous_snd).continuousAt (c.open_target.mem_nhds az)
  have near₂:∀ᶠ v in 𝓝 a,P.eval ((-(σ*α))*v.1) (c.symm v.2.2)∈θ.source:=
    ycont (θ.open_source.mem_nhds (show P.eval ((-(σ*α))*a.1) (c.symm a.2.2)∈θ.source by rw [←sy];exact ay))
  have inv:∀ᶠ v in 𝓝 a,G (H v)=v:=by
    filter_upwards [near₁,near₂] with v v₁ v₂
    apply Prod.ext
    · change α*v.1/α=v.1;field_simp
    apply Prod.ext
    · change K*(v.2.1-1/4)/K+1/4=v.2.1;field_simp;ring
    change c (P.eval (σ*(α*v.1)) (θ.symm (θ (P.eval (-(σ*α)*v.1) (c.symm v.2.2)))))=v.2.2
    rw [θ.left_inv v₂,show -(σ*α)*v.1=-(σ*(α*v.1)) by ring,←P.add,add_neg_cancel,P.zero,c.right_inv v₁]
  have invZ:(fun w:E=>ginv (h w))=ᶠ[𝓝 z]id:=by
    filter_upwards [R.continuous.continuousAt.tendsto.eventually inv] with w hw
    rw [repr];change R.symm (G (S (S.symm (H (R w)))))=w
    rw [S.apply_symm_apply,hw,R.symm_apply_apply]
  have row:(fun w:E=>h w 0)=⇑((α • (axisRead 0:E→L[ℝ]ℝ)):E→L[ℝ]ℝ):=by
    funext w
    rw [repr]
    change α*(R w).1=α*(w 0)
    rfl
  have slot(b:Ix4):actualChartJacobian h z 0 b=α*(eAxis b 0):=by
    change fderiv ℝ (fun w:E=>h w 0) z (eAxis b)=_
    rw [row,(α • (axisRead 0:E→L[ℝ]ℝ)).fderiv]
    rfl
  refine ⟨hh,actual_chartJacobian_unit_of_local_inverse h ginv z (hh.differentiableAt (by simp)) (gg.differentiableAt (by simp)) invZ,?_,?_⟩
  · rw [slot];simp [α,eAxis]
  · intro i;rw [slot];simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_inverse_material_chart_of_the_extreme_signed_switch_has_a_smooth_physical_inverse_and_exactly_the_required_nonsingular_temporal_coframe
