import C30RSeatEndsTheActualMixedCanonicalCapOnEitherSheetPullsBackThroughItsOwnGenuineAngularZoomToTheWholeStaticFourMetricWithoutPrescribingTheCompensatedColumnsR2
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

def actualOrdinaryOrientedRatioInverse
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side gap ε T σ:ℝ)(center:Ω)(P:StationaryFlow C)
 (a θ:OpenPartialHomeomorph C Ω)(z:E):E:=
 let w:=c30rTod5CanonicalTravelSlots z
 let y:=P.eval (-w.1) (a.symm (center+ε • w.2.2))
 actualAxisRepack.symm (T+σ*w.1,L (side*gap*ε*(w.2.1-1/4),θ y))

/-- The actual zero-cut angle is the backwards physical stationary angle.
The same source covers translated original times T; both the angular zoom
and the signed radial gap have real nonzero differentials. -/
theorem the_actual_unequal_normal_ordinary_chart_has_a_genuine_foliated_coordinate_inverse_with_its_original_time_orientation_on_both_pages_of_the_physical_double
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side gap ε T σ:ℝ)(ori:σ^2=1)(ds:side≠0)(gg:gap≠0)(ee:ε≠0)(center:Ω)
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (a θ:OpenPartialHomeomorph C Ω)
 (af:ContMDiffOn PC PC ∞ a a.source)(ab:ContMDiffOn PC PC ∞ a.symm a.target)
 (θf:ContMDiffOn PC PC ∞ θ θ.source)(θb:ContMDiffOn PC PC ∞ θ.symm θ.target)
 (z:E):
 let R:=c30rTod5CanonicalTravelSlots
 let w:=R z
 let foot:=center+ε • w.2.2
 let y:=P.eval (-w.1) (a.symm foot)
 let h:=actualOrdinaryOrientedRatioInverse L side gap ε T σ center P a θ
 foot∈a.target→y∈θ.source→ContDiffAt ℝ ∞ h z ∧ IsUnit (actualChartJacobian h z).det ∧
 actualChartJacobian h z 0 0=σ ∧ ∀i:Ix3,actualChartJacobian h z 0 i.succ=0:=by
 intro R w foot y h fx yy
 let S:=c30rTod5AbsoluteStationarySignedTravelSlots L
 let k:=side*gap*ε
 have kn:k≠0:=mul_ne_zero (mul_ne_zero ds gg) ee
 let A:=fun u:V=>center+ε • u.2.2
 let α:=fun u:V=>(-u.1,A u)
 let β:=fun v:V=>(σ*(v.1-T),v.2.2)
 let f:=fun u:V=>(T+σ*u.1,k*(u.2.1-1/4),θ (P.eval (-u.1) (a.symm (A u))))
 let inv:=fun v:V=>(σ*(v.1-T),v.2.1/k+1/4,ε⁻¹ • (a (P.eval (σ*(v.1-T)) (θ.symm v.2.2))-center))
 have As:ContDiff ℝ ∞ A:=by dsimp [A];fun_prop
 have αs:ContDiff ℝ ∞ α:=contDiff_fst.neg.prodMk As
 have βs:ContDiff ℝ ∞ β:=(contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk (contDiff_snd.comp contDiff_snd)
 have old:=actualMixedSmoothReceivingCompensatedAngularReader P flow a θ ab θf (-w.1) foot fx yy
 have os:ContDiffAt ℝ ∞ (fun u:V=>θ (P.eval (-u.1) (a.symm (A u)))) w:=old.comp (f:=α) w αs.contDiffAt
 have fs:ContDiffAt ℝ ∞ f w:=(contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffAt.prodMk
   ((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).contDiffAt.prodMk os)
 have ot:(f w).2.2∈θ.target:=θ.map_source yy
 have eqy:θ.symm (f w).2.2=y:=θ.left_inv yy
 have tim:σ*((f w).1-T)=w.1:=by change σ*(T+σ*w.1-T)=w.1;linear_combination w.1*ori
 have undo:P.eval (σ*((f w).1-T)) (θ.symm (f w).2.2)=a.symm foot:=by
   rw [eqy,tim];change P.eval w.1 (P.eval (-w.1) _)=_;rw [←P.add,add_neg_cancel,P.zero]
 have new:=actualMixedSmoothReceivingCompensatedAngularReader P flow θ a θb af (σ*((f w).1-T)) (f w).2.2 ot (undo ▸ a.map_target fx)
 have ns:ContDiffAt ℝ ∞ (fun v:V=>a (P.eval (σ*(v.1-T)) (θ.symm v.2.2))) (f w):=new.comp (f:=β) (f w) βs.contDiffAt
 have nsc:ContDiffAt ℝ ∞ (fun v:V=>a (P.eval (σ*(v.1-T)) (θ.symm v.2.2))-center) (f w):=ns.sub (contDiffAt_const (c:=center))
 have fac:ContDiffAt ℝ ∞ (fun v:V=>ε⁻¹ • (a (P.eval (σ*(v.1-T)) (θ.symm v.2.2))-center)) (f w):=
    (contDiffAt_const (c:=(ε⁻¹ : ℝ))).smul nsc
 have gs:ContDiffAt ℝ ∞ inv (f w):=(contDiff_const.mul (contDiff_fst.sub contDiff_const)).contDiffAt.prodMk
   ((((contDiff_fst.comp contDiff_snd).div_const k).add contDiff_const).contDiffAt.prodMk
      fac)
 have eq:h=S.symm∘f∘R:=by rfl
 have hs:ContDiffAt ℝ ∞ h z:=by rw [eq];exact S.symm.contDiff.contDiffAt.comp z (fs.comp z R.contDiff.contDiffAt)
 let ginv:=R.symm∘inv∘S
 have here:S (h z)=f w:=by rw [eq];exact S.apply_symm_apply _
 have gis:ContDiffAt ℝ ∞ ginv (h z):=R.symm.contDiff.contDiffAt.comp _ ((here.symm ▸ gs).comp _ S.contDiff.contDiffAt)
 have ac:ContinuousAt (fun v:V=>a.symm (A v)) w:=(a.continuousAt_symm fx).comp (f:=A) (x:=w) As.continuous.continuousAt
 have oc:ContinuousAt (fun v:V=>P.eval (-v.1) (a.symm (A v))) w:=
   (flow.continuous.continuousAt:ContinuousAt (fun v:ℝ×C=>P.eval v.1 v.2) (-w.1,a.symm foot)).comp (f:=fun v:V=>(-v.1,a.symm (A v))) (continuous_fst.continuousAt.neg.prodMk ac)
 have close:∀ᶠ v in 𝓝 w,inv (f v)=v:=by
   filter_upwards [As.continuous.continuousAt.preimage_mem_nhds (a.open_target.mem_nhds fx),
     oc.preimage_mem_nhds (θ.open_source.mem_nhds yy)] with v va vy
   apply Prod.ext
   · change σ*(T+σ*v.1-T)=v.1;linear_combination v.1*ori
   apply Prod.ext
   · change k*(v.2.1-1/4)/k+1/4=v.2.1;field_simp [kn] <;> ring
   change ε⁻¹ • (a (P.eval (σ*(T+σ*v.1-T)) (θ.symm (θ (P.eval (-v.1) (a.symm (A v))))))-center)=v.2.2
   rw [θ.left_inv vy,show σ*(T+σ*v.1-T)=v.1 by linear_combination v.1*ori,←P.add,add_neg_cancel,P.zero,a.right_inv va]
   simp [A,←mul_smul,ee]
 have gi:(fun v:E=>ginv (h v))=ᶠ[𝓝 z]id:=by
   filter_upwards [R.continuous.continuousAt.tendsto.eventually close] with v hv
   rw [eq];change R.symm (inv (S (S.symm (f (R v)))))=v
   rw [S.apply_symm_apply,hv,R.symm_apply_apply]
 have time:(fun v:E=>h v 0)=fun v:E=>T+σ*(axisRead 0) v:=rfl
 have td:HasFDerivAt (fun v:E=>T+σ*(axisRead 0) v) (σ • (axisRead 0)) z:=((axisRead 0).hasFDerivAt.const_smul σ).const_add T
 have row(i:Ix4):actualChartJacobian h z 0 i=σ*eAxis i 0:=by
   change fderiv ℝ (fun v:E=>h v 0) z (eAxis i)=_
   rw [time,td.fderiv];rfl
 exact ⟨hs,actual_chartJacobian_unit_of_local_inverse h ginv z (hs.differentiableAt (by simp)) (gis.differentiableAt (by simp)) gi,
   by rw [row];simp [eAxis],fun i=>by rw [row];simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]⟩
/-- The signed time column is the true backwards stationary angular velocity,
and the full spatial angular zoom is the differential of the same physical
transition.  No periodic time or differentiable shift of material labels
is assumed. -/
theorem the_two_physical_ordinary_normal_scales_have_the_actual_compensated_angular_and_radial_columns_with_their_correct_original_time_orientation
  (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side g ε T σ:ℝ)(center:Ω)
  (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
  (c θ:OpenPartialHomeomorph C Ω)(cb:ContMDiffOn PC PC ∞ c.symm c.target)
  (fw:ContMDiffOn PC PC ∞ θ θ.source)(z:E):
  let R:=c30rTod5CanonicalTravelSlots
  let a:=R z
  let q:= -a.1
  let foot:=center+ε • a.2.2
  let y:=P.eval q (c.symm foot)
  let J:=fderiv ℝ (fun β:Ω=>θ (P.eval q (c.symm β))) foot
  let Y:=deriv (fun t:ℝ=>θ (P.eval t y)) 0
  let h:=actualOrdinaryOrientedRatioInverse L side g ε T σ center P c θ
  foot∈c.target→y∈θ.source→∀v:V,
    c30rTod5TrueSignedTubeColumns L (fderiv ℝ h z (R.symm v))=
       (σ*v.1,side*g*ε*v.2.1,J (ε • v.2.2)+(-v.1) • Y):=by
  intro R a q foot y J Y h az ay
  let S:=c30rTod5AbsoluteStationarySignedTravelSlots L
  let F:ℝ×Ω→Ω:=fun p=>θ (P.eval p.1 (c.symm p.2))
  let p:ℝ×Ω:=(q,foot)
  have fC:ContDiffAt ℝ ∞ F p:=actualMixedSmoothReceivingCompensatedAngularReader P flow c θ cb fw q foot az ay
  let B:=fderiv ℝ F p
  have fs:HasFDerivAt F B p:=(fC.differentiableAt (by simp)).hasFDerivAt
  have incT:HasDerivAt (fun t:ℝ=>(t+q,foot)) ((1:ℝ),(0:Ω)) 0:=by
    simpa only [id_eq] using ((hasDerivAt_id (0:ℝ)).add_const q).prodMk (hasDerivAt_const (0:ℝ) foot)
  have dirT:B (1,0)=Y:=by
    have atzero:p=(0+q,foot):=by simp [p]
    have dT:=fs.comp_hasDerivAt_of_eq (0:ℝ) incT atzero
    have idF:(F∘(fun t:ℝ=>(t+q,foot)))=(fun t:ℝ=>θ (P.eval t y)):=by
      funext t;change θ (P.eval (t+q) (c.symm foot))=θ (P.eval t (P.eval q (c.symm foot)));rw [P.add]
    rw [idF] at dT
    exact dT.deriv.symm
  let inj:Ω→L[ℝ]ℝ×Ω:=(0:Ω→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ω)
  have ir:HasFDerivAt (fun β:Ω=>(q,β)) inj foot:=(hasFDerivAt_const q foot).prodMk (hasFDerivAt_id foot)
  have jr: J=B.comp inj:= (fs.comp foot ir).fderiv
  have both(t:ℝ)(u:Ω): B (t,u)=J u+t • Y:=by
    rw [show (t,u)=((0:ℝ),u)+t • ((1:ℝ),(0:Ω)) by ext <;> simp,map_add,map_smul,dirT,jr]
    rfl
  let t:V→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Ω)
  let b:V→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let o:V→L[ℝ]Ω:=(ContinuousLinearMap.snd ℝ ℝ Ω).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Ω))
  let dp:V→L[ℝ]ℝ×Ω:=(-t).prod (ε • o)
  let pr:V→ℝ×Ω:=fun v=>(-t v,center+ε • o v)
  let K:=side*g*ε
  let DP:V→L[ℝ]V:=(σ • t).prod ((K • b).prod (B.comp dp))
  let f:V→V:=fun v=>(T+σ*t v,K*(b v-1/4),F (pr v))
  have dpr:HasFDerivAt pr dp a:=(t.hasFDerivAt.neg).prodMk (((ε • o).hasFDerivAt).const_add center)
  have df:HasFDerivAt f DP a:=by
    have d₁:HasFDerivAt (fun v:V=>T+σ*t v) (σ • t) a:=(t.hasFDerivAt.const_smul σ).const_add T
    have d₂:HasFDerivAt (fun v:V=>K*(b v-1/4)) (K • b) a:=(b.hasFDerivAt.sub_const (1/4:ℝ)).const_smul K
    exact d₁.prodMk (d₂.prodMk ((show HasFDerivAt F B (pr a) from fs).comp a dpr))
  have repr:h=S.symm∘f∘R:=rfl
  have dh:HasFDerivAt h ((S.symm:V→L[ℝ]E).comp (DP.comp (R:E→L[ℝ]V))) z:=by
    rw [repr]
    exact (S.symm:V→L[ℝ]E).hasFDerivAt.comp z (df.comp z (R:E→L[ℝ]V).hasFDerivAt)
  intro v
  rw [dh.fderiv]
  change S (S.symm (DP (R (R.symm v))))=_
  rw [R.apply_symm_apply,S.apply_symm_apply]
  change (σ*v.1,K*v.2.1,B (-v.1,ε • v.2.2))=_
  rw [both]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_unequal_normal_ordinary_chart_has_a_genuine_foliated_coordinate_inverse_with_its_original_time_orientation_on_both_pages_of_the_physical_double
#print axioms EMClassification.C30RSeatEnds.the_two_physical_ordinary_normal_scales_have_the_actual_compensated_angular_and_radial_columns_with_their_correct_original_time_orientation
