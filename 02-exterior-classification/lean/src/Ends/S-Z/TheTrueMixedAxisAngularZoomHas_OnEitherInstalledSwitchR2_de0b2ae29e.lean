import C30RSeatEndsTheActualMixedTwoNormalZoomHasAGenuineSmoothSignedSwitchCoordinateInverseAndItsExactPhysicalTimeRowOnEveryOriginalReceivingAngleAtEveryCommonTimeTranslateR3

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

/-- The signed time column is the true backwards stationary angular velocity,
and the full spatial angular zoom is the differential of the same physical
transition.  No periodic time or differentiable shift of material labels
is assumed. -/
theorem the_true_original_mixed_two_axis_zoom_has_the_literal_compensated_time_and_spatial_columns_of_its_own_signed_physical_material_chart
  (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(side g ε T:ℝ)(center:Ω)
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
  let h:=actualMixedCorotatingSignedRatioInverse L side g ε T center P c θ
  foot∈c.target→y∈θ.source→∀v:V,
    c30rTod5TrueSignedTubeColumns L (fderiv ℝ h z (R.symm v))=
       (v.1,side*g*ε*v.2.1,J (ε • v.2.2)+(-v.1) • Y):=by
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
  let DP:V→L[ℝ]V:=t.prod ((K • b).prod (B.comp dp))
  let f:V→V:=fun v=>(T+t v,K*(b v-1/4),F (pr v))
  have dpr:HasFDerivAt pr dp a:=(t.hasFDerivAt.neg).prodMk (((ε • o).hasFDerivAt).const_add center)
  have df:HasFDerivAt f DP a:=by
    have d₁:HasFDerivAt (fun v:V=>T+t v) t a:=t.hasFDerivAt.const_add T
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
  change (v.1,K*v.2.1,B (-v.1,ε • v.2.2))=_
  rw [both]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_original_mixed_two_axis_zoom_has_the_literal_compensated_time_and_spatial_columns_of_its_own_signed_physical_material_chart
