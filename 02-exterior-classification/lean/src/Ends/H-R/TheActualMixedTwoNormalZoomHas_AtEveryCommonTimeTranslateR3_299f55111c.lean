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

def actualMixedCorotatingSignedRatioInverse
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side gap ε T:ℝ)(center:Ω)(P:StationaryFlow C)
 (a θ:OpenPartialHomeomorph C Ω)(z:E):E:=
 let w:=c30rTod5CanonicalTravelSlots z
 let y:=P.eval (-w.1) (a.symm (center+ε • w.2.2))
 actualAxisRepack.symm (T+w.1,L (side*gap*ε*(w.2.1-1/4),θ y))

theorem actualMixedSmoothReceivingCompensatedAngularReader (P:StationaryFlow C)
 (flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (a b:OpenPartialHomeomorph C Ω)(as':ContMDiffOn PC PC ∞ a.symm a.target)(bs:ContMDiffOn PC PC ∞ b b.source)
 (t:ℝ)(x:Ω)(hx:x∈a.target)(hy:P.eval t (a.symm x)∈b.source):
 ContDiffAt ℝ ∞ (fun w:ℝ×Ω=>b (P.eval w.1 (a.symm w.2))) (t,x):=by
 let I:=𝓘(ℝ,ℝ×Ω)
 have u:ContMDiffAt I PC ∞ (fun w:ℝ×Ω=>a.symm w.2) (t,x):=
    (as'.contMDiffAt (a.open_target.mem_nhds hx)).comp _ contDiff_snd.contDiffAt.contMDiffAt
 have v:ContMDiffAt I RModel ∞ (fun w:ℝ×Ω=>w.1) (t,x):=contDiff_fst.contDiffAt.contMDiffAt
 have uv:ContMDiffAt I (RModel.prod PC) ∞ (fun w:ℝ×Ω=>(w.1,a.symm w.2)) (t,x):=v.prodMk u
 let Bp:=fun u:ℝ×C=>P.eval u.1 u.2
 let fetch:=fun v:ℝ×Ω=>(v.1,a.symm v.2)
 have P₀:ContMDiffAt (RModel.prod PC) PC ∞ Bp (fetch (t,x)):=flow _
 have θ₀:ContMDiffAt PC PC ∞ b (Bp (fetch (t,x))):=bs.contMDiffAt (b.open_source.mem_nhds hy)
 have combo:ContMDiffAt I PC ∞ (b∘(Bp∘fetch)) (t,x):=θ₀.comp (t,x) (P₀.comp (t,x) uv)
 exact combo.contDiffAt



/-- The actual zero-cut angle is the backwards physical stationary angle.
The same source covers translated original times T; both the angular zoom
and the signed radial gap have real nonzero differentials. -/
theorem the_mixed_physical_receiving_angle_and_its_same_actual_zero_cut_label_give_a_genuine_foliated_smooth_coordinate_change_on_either_page_of_every_positive_ratio_switch
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side gap ε T:ℝ)(ds:side≠0)(gg:gap≠0)(ee:ε≠0)(center:Ω)
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (a θ:OpenPartialHomeomorph C Ω)
 (af:ContMDiffOn PC PC ∞ a a.source)(ab:ContMDiffOn PC PC ∞ a.symm a.target)
 (θf:ContMDiffOn PC PC ∞ θ θ.source)(θb:ContMDiffOn PC PC ∞ θ.symm θ.target)
 (z:E):
 let R:=c30rTod5CanonicalTravelSlots
 let w:=R z
 let foot:=center+ε • w.2.2
 let y:=P.eval (-w.1) (a.symm foot)
 let h:=actualMixedCorotatingSignedRatioInverse L side gap ε T center P a θ
 foot∈a.target→y∈θ.source→ContDiffAt ℝ ∞ h z ∧ IsUnit (actualChartJacobian h z).det ∧
 actualChartJacobian h z 0 0=1 ∧ ∀i:Ix3,actualChartJacobian h z 0 i.succ=0:=by
 intro R w foot y h fx yy
 let S:=c30rTod5AbsoluteStationarySignedTravelSlots L
 let k:=side*gap*ε
 have kn:k≠0:=mul_ne_zero (mul_ne_zero ds gg) ee
 let A:=fun u:V=>center+ε • u.2.2
 let α:=fun u:V=>(-u.1,A u)
 let β:=fun v:V=>(v.1-T,v.2.2)
 let f:=fun u:V=>(T+u.1,k*(u.2.1-1/4),θ (P.eval (-u.1) (a.symm (A u))))
 let inv:=fun v:V=>(v.1-T,v.2.1/k+1/4,ε⁻¹ • (a (P.eval (v.1-T) (θ.symm v.2.2))-center))
 have As:ContDiff ℝ ∞ A:=by dsimp [A];fun_prop
 have αs:ContDiff ℝ ∞ α:=contDiff_fst.neg.prodMk As
 have βs:ContDiff ℝ ∞ β:=(contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.comp contDiff_snd)
 have old:=actualMixedSmoothReceivingCompensatedAngularReader P flow a θ ab θf (-w.1) foot fx yy
 have os:ContDiffAt ℝ ∞ (fun u:V=>θ (P.eval (-u.1) (a.symm (A u)))) w:=old.comp (f:=α) w αs.contDiffAt
 have fs:ContDiffAt ℝ ∞ f w:=(contDiff_const.add contDiff_fst).contDiffAt.prodMk
   ((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).contDiffAt.prodMk os)
 have ot:(f w).2.2∈θ.target:=θ.map_source yy
 have eqy:θ.symm (f w).2.2=y:=θ.left_inv yy
 have tim:(f w).1-T=w.1:=by change T+w.1-T=w.1;ring
 have undo:P.eval ((f w).1-T) (θ.symm (f w).2.2)=a.symm foot:=by
   rw [eqy,tim];change P.eval w.1 (P.eval (-w.1) _)=_;rw [←P.add,add_neg_cancel,P.zero]
 have new:=actualMixedSmoothReceivingCompensatedAngularReader P flow θ a θb af ((f w).1-T) (f w).2.2 ot (undo ▸ a.map_target fx)
 have ns:ContDiffAt ℝ ∞ (fun v:V=>a (P.eval (v.1-T) (θ.symm v.2.2))) (f w):=new.comp (f:=β) (f w) βs.contDiffAt
 have nsc:ContDiffAt ℝ ∞ (fun v:V=>a (P.eval (v.1-T) (θ.symm v.2.2))-center) (f w):=ns.sub (contDiffAt_const (c:=center))
 have fac:ContDiffAt ℝ ∞ (fun v:V=>ε⁻¹ • (a (P.eval (v.1-T) (θ.symm v.2.2))-center)) (f w):=
    (contDiffAt_const (c:=(ε⁻¹ : ℝ))).smul nsc
 have gs:ContDiffAt ℝ ∞ inv (f w):=(contDiff_fst.sub contDiff_const).contDiffAt.prodMk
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
   · change T+v.1-T=v.1;ring
   apply Prod.ext
   · change k*(v.2.1-1/4)/k+1/4=v.2.1;field_simp [kn] <;> ring
   change ε⁻¹ • (a (P.eval (T+v.1-T) (θ.symm (θ (P.eval (-v.1) (a.symm (A v))))))-center)=v.2.2
   rw [θ.left_inv vy,show T+v.1-T=v.1 by ring,←P.add,add_neg_cancel,P.zero,a.right_inv va]
   simp [A,←mul_smul,ee]
 have gi:(fun v:E=>ginv (h v))=ᶠ[𝓝 z]id:=by
   filter_upwards [R.continuous.continuousAt.tendsto.eventually close] with v hv
   rw [eq];change R.symm (inv (S (S.symm (f (R v)))))=v
   rw [S.apply_symm_apply,hv,R.symm_apply_apply]
 have time:(fun v:E=>h v 0)=fun v:E=>T+(axisRead 0) v:=rfl
 have td:HasFDerivAt (fun v:E=>T+(axisRead 0) v) (axisRead 0) z:=(axisRead 0).hasFDerivAt.const_add T
 have row(i:Ix4):actualChartJacobian h z 0 i=eAxis i 0:=by
   change fderiv ℝ (fun v:E=>h v 0) z (eAxis i)=_
   rw [time,td.fderiv];rfl
 exact ⟨hs,actual_chartJacobian_unit_of_local_inverse h ginv z (hs.differentiableAt (by simp)) (gis.differentiableAt (by simp)) gi,
   by rw [row];simp [eAxis],fun i=>by rw [row];simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_mixed_physical_receiving_angle_and_its_same_actual_zero_cut_label_give_a_genuine_foliated_smooth_coordinate_change_on_either_page_of_every_positive_ratio_switch
