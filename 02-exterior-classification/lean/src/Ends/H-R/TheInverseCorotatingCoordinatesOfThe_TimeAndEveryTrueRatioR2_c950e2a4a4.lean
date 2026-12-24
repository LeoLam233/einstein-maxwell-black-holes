import C30RSeatEndsTheActualInverseScaledCorotatingChartOfEitherOriginalSignedSwitchIsSmoothWithAnInvertibleFullJacobianAndTheExactPhysicalTimeRowR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

/-- All spatial derivatives are taken at the actual old angular label.
The time derivative is exactly the original Killing action evaluated at
the received mark, even for unbounded old time. -/
theorem the_inverse_clock_of_the_genuine_charged_extreme_switch_uses_the_actual_spatial_derivative_of_its_old_angle_and_the_literal_opposite_stationary_speed_on_the_time_column
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(σ side g ε:ℝ)(sign:σ^2=1)
    (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
    (θ:OpenPartialHomeomorph C Ω)(fw:ContMDiffOn PC PC ∞ θ θ.source)
    (k:C)(z:E):
    let R:=c30rTod5CanonicalTravelSlots
    let a:=R z
    let q:= -a.1/ε
    let c:=chartAt Ω k
    let y:=P.eval q (c.symm a.2.2)
    let J:=fderiv ℝ (fun β:Ω=>θ (P.eval q (c.symm β))) a.2.2
    let Y:=deriv (fun t:ℝ=>θ (P.eval t y)) 0
    let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P θ k
    a.2.2∈c.target→y∈θ.source→∀v:V,
     c30rTod5TrueSignedTubeColumns L (fderiv ℝ h z (R.symm v))=
       (σ/ε*v.1,side*g*ε*v.2.1,J v.2.2+(-v.1/ε) • Y):=by
  intro R a q c y J Y h az ay
  let S:=c30rTod5AbsoluteStationarySignedTravelSlots L
  let F:ℝ×Ω→Ω:=fun p=>θ (P.eval p.1 (c.symm p.2))
  let p:ℝ×Ω:=(q,a.2.2)
  have ang:ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun w:ℝ×Ω=>c.symm w.2) p:=
    ((contMDiffOn_chart_symm (I:=PC) (x:=k)).contMDiffAt (c.open_target.mem_nhds az)).comp p contDiff_snd.contDiffAt.contMDiffAt
  have tC:ContMDiffAt 𝓘(ℝ,ℝ×Ω) RModel ∞ (fun w:ℝ×Ω=>w.1) p:=contDiff_fst.contDiffAt.contMDiffAt
  let Bp:=fun u:ℝ×C=>P.eval u.1 u.2
  let fetch:=fun u:ℝ×Ω=>(u.1,c.symm u.2)
  have P₀:ContMDiffAt (RModel.prod PC) PC ∞ Bp (fetch p):=flow _
  have θ₀:ContMDiffAt PC PC ∞ θ (Bp (fetch p)):=fw.contMDiffAt (θ.open_source.mem_nhds ay)
  have combo:ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (θ∘(Bp∘fetch)) p:=θ₀.comp p (P₀.comp p (tC.prodMk ang))
  have fC:ContDiffAt ℝ ∞ F p:=by simpa only [Function.comp_def,F,Bp,fetch] using combo.contDiffAt
  let B:=fderiv ℝ F p
  have fs:HasFDerivAt F B p:=(fC.differentiableAt (by simp)).hasFDerivAt
  have incT:HasDerivAt (fun t:ℝ=>(t+q,a.2.2)) ((1:ℝ),(0:Ω)) 0:=by
    simpa only [id_eq] using ((hasDerivAt_id (0:ℝ)).add_const q).prodMk (hasDerivAt_const (0:ℝ) a.2.2)
  have dirT:B (1,0)=Y:=by
    have atzero:p=(0+q,a.2.2):=by simp [p]
    have dT:=fs.comp_hasDerivAt_of_eq (0:ℝ) incT atzero
    have idF:(F∘(fun t:ℝ=>(t+q,a.2.2)))=(fun t:ℝ=>θ (P.eval t y)):=by
      funext t;change θ (P.eval (t+q) (c.symm a.2.2))=θ (P.eval t (P.eval q (c.symm a.2.2)));rw [P.add]
    rw [idF] at dT
    exact dT.deriv.symm
  let inj:Ω→L[ℝ]ℝ×Ω:=(0:Ω→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ω)
  have ir:HasFDerivAt (fun β:Ω=>(q,β)) inj a.2.2:=(hasFDerivAt_const q a.2.2).prodMk (hasFDerivAt_id a.2.2)
  have jr: J=B.comp inj:= (fs.comp a.2.2 ir).fderiv
  have both(t:ℝ)(u:Ω): B (t,u)=J u+t • Y:=by
    rw [show (t,u)=((0:ℝ),u)+t • ((1:ℝ),(0:Ω)) by ext <;> simp,map_add,map_smul,dirT,jr]
    rfl
  let t:V→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)
  let b:V→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let o:V→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let pr:V→L[ℝ]ℝ×Ω:=((-(ε⁻¹)) • t).prod o
  let K:=side*g*ε
  let DP:V→L[ℝ]V:=((σ/ε) • t).prod ((K • b).prod (B.comp pr))
  let f:V→V:=fun w=>(σ/ε*t w,K*(b w-1/4),F (pr w))
  have px:pr a=p:=by apply Prod.ext <;> (first | rfl | change -(ε⁻¹)*a.1= -a.1/ε;ring)
  have df:HasFDerivAt f DP a:=by
    have d₁:=((σ/ε) • t).hasFDerivAt (x:=a)
    have d₂:HasFDerivAt (fun w:V=>K*(b w-1/4)) (K • b) a:=(b.hasFDerivAt.sub_const (1/4:ℝ)).const_smul K
    exact d₁.prodMk (d₂.prodMk ((px.symm ▸ fs : HasFDerivAt F B (pr a)).comp a pr.hasFDerivAt))
  have repr:h=S.symm∘f∘R:=by
    funext w
    change actualAxisRepack.symm (σ*(R w).1/ε,L (side*g*ε*((R w).2.1-1/4),θ (P.eval (-(σ*(σ*(R w).1/ε))) (c.symm (R w).2.2))))=
       actualAxisRepack.symm (σ/ε*(R w).1,L (side*g*ε*((R w).2.1-1/4),θ (P.eval (-(ε⁻¹)*(R w).1) (c.symm (R w).2.2))))
    rw [show σ*(R w).1/ε=σ/ε*(R w).1 by ring,show -(σ*(σ/ε*(R w).1))= -(ε⁻¹)*(R w).1 by
      calc
       _= -(σ^2)*(ε⁻¹)*(R w).1:=by ring
       _=_:=by rw [sign];ring]
  have dh:HasFDerivAt h ((S.symm:V→L[ℝ]E).comp (DP.comp (R:E→L[ℝ]V))) z:=by
    rw [repr]
    exact (S.symm:V→L[ℝ]E).hasFDerivAt.comp z (df.comp z (R:E→L[ℝ]V).hasFDerivAt)
  intro v
  rw [dh.fderiv]
  change S (S.symm (DP (R (R.symm v))))=_
  rw [R.apply_symm_apply,S.apply_symm_apply]
  change (σ/ε*v.1,K*v.2.1,B (-(ε⁻¹)*v.1,v.2.2))=_
  rw [both,show -(ε⁻¹)*v.1= -v.1/ε by ring]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_inverse_clock_of_the_genuine_charged_extreme_switch_uses_the_actual_spatial_derivative_of_its_old_angle_and_the_literal_opposite_stationary_speed_on_the_time_column
