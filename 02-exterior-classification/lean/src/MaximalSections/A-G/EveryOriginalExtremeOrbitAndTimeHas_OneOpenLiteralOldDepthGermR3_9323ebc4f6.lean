import C30RTod5TheSameActualExtremeClockReadsTheWholeSignedSwitchSpacetimeThroughItsLiteralOriginalScaledCorotatingWriterR2
import C30RSeatEndsTheActualExtremeTravelCapKeepsTheFullOriginalNormalizedChargedModelAndBothTrueAngularMotionsOnItsOwnGaussianAndAngularScreen

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

set_option maxHeartbeats 0 in
/-- At a true old extreme orbit and any original time the chosen
normalized writer hits the original event and has an open smooth
germ reading the actual unmodified logarithmic radial depth. -/
theorem c30rTod5_every_actual_extreme_orbit_event_uses_its_original_normalized_receiver_with_the_same_open_radial_depth_and_smooth_physical_germ
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(l b η:ℝ)
    (et:e.target=Ioi b×ˢ(univ:Set Y))
    (es:letI:=H.actualOrbitChartedSpace;ContMDiffOn (RModel.prod I₂) CutModel ∞ e.symm e.target)
    (j:ℝ→ℝ×Y→M)(Γ:Y→ℝ)(Φ:Y×ℝ→Y)(P:StationaryFlow Y)
    (up:Bool)(Es:ℝ→ℝ→Y→M)
    (Psm:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×Y=>P.eval z.1 z.2))
    (zero:∀a>l,∀y,(N.product (0,e.symm (a,y))).val=Es (Real.exp (-a)) 0 y)
    (fly:∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (Es r 0 y)=Es r (orientedStationaryTime up 1*t) (P.eval (orientedStationaryTime up 1*t) y))
    (scaled:∀i ε t r y,originalChargedScaledCorotatingEvent j i Γ Φ ε (c30rTod5CanonicalTravelSlots.symm (t,r,y))=
      Es (ε*r) (t/ε) ((chartAt Ω i).symm y))
    (ε:ℝ)(ep:0<ε)(q:Q)(qs:q∈e.source)(t:ℝ)
    (deep:l<(e q).1)(rsmall:Real.exp (-(e q).1)<η)
    (i:Y)(inRoom:P.eval (orientedStationaryTime up 1*t) (e q).2∈(chartAt Ω i).source):
    let x:=Real.exp (-(e q).1)/ε
    let p:=c30rTod5CanonicalTravelSlots.symm
      (orientedStationaryTime up 1*ε*t,x,chartAt Ω i (P.eval (orientedStationaryTime up 1*t) (e q).2))
    let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
    X p=(N.product (t,q)).val ∧ axisRead 1 p=x ∧
    chargedGaussianAngleProjection p=chartAt Ω i (P.eval (orientedStationaryTime up 1*t) (e q).2) ∧
    ContMDiffAt STModel STModel ∞ X p ∧
    ∀ᶠ w in 𝓝 p,∃m:H.actualOutsideOpen,
      X w=m.val ∧ H.actualOrbitProjection m∈e.source ∧
        Real.exp (-(e (H.actualOrbitProjection m)).1)=ε*axisRead 1 w:=by
  classical
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro x z X
  let c:=chartAt Ω i
  let sg:=orientedStationaryTime up 1
  have s₂:sg*sg=1:=by cases up <;> norm_num [sg,orientedStationaryTime]
  let time(w:E):ℝ:=sg*(axisRead 0 w)/ε
  let rad(w:E):ℝ:=ε*axisRead 1 w
  let ang(w:E):Y:=c.symm (chargedGaussianAngleProjection w)
  let y(w:E):Y:=P.eval (-(sg*time w)) (ang w)
  let depth(w:E):ℝ:= -Real.log (rad w)
  let orbit(w:E):Q:=e.symm (depth w,y w)
  let F(w:E):H.actualOutsideOpen:=N.product (time w,orbit w)
  let B:Set E:={w|rad w∈Ioo 0 η ∧ max b l<depth w ∧ chargedGaussianAngleProjection w∈c.target}
  have row(w:E):c30rTod5CanonicalTravelSlots w=(axisRead 0 w,axisRead 1 w,chargedGaussianAngleProjection w):=rfl
  have readz:(axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z)=
      (sg*ε*t,x,c (P.eval (sg*t) (e q).2)):=
    (row z).symm.trans (c30rTod5CanonicalTravelSlots.apply_symm_apply _)
  have zt:time z=t:=by
    dsimp only [time]
    have Z:axisRead 0 z=sg*ε*t:=congrArg Prod.fst readz
    rw [Z]
    rw [show sg*(sg*ε*t)=(sg*sg)*ε*t by ring,s₂,one_mul,mul_div_cancel_left₀ t ep.ne']
  have zr:rad z=Real.exp (-(e q).1):=by
    dsimp only [rad]
    have Z:axisRead 1 z=x:=congrArg (fun w:ℝ×ℝ×Ω=>w.2.1) readz
    rw [Z]
    change ε*(Real.exp (-(e q).1)/ε)=_
    field_simp [ep.ne']
  have zz:chargedGaussianAngleProjection z=c (P.eval (sg*t) (e q).2):=
    congrArg (fun w:ℝ×ℝ×Ω=>w.2.2) readz
  have yi:y z=(e q).2:=by
    dsimp only [y,ang]
    rw [zt,zz,c.left_inv inRoom,←P.add,neg_add_cancel,P.zero]
  have zd:depth z=(e q).1:=by dsimp only [depth];rw [zr,Real.log_exp,neg_neg]
  have org:orbit z=q:=by dsimp only [orbit];rw [zd,yi,Prod.mk.eta,e.left_inv qs]
  have qB:b<(e q).1:=by
    have g:=e.map_source qs
    rw [et] at g
    exact g.1
  have zB:z∈B:=⟨⟨zr.symm ▸ Real.exp_pos _,zr.symm ▸ rsmall⟩,by rw [zd];exact max_lt qB deep,zz.symm ▸ c.map_source inRoom⟩
  have radC:Continuous rad:=continuous_const.mul (axisRead 1).continuous
  have depthC:ContinuousOn depth (rad ⁻¹' Ioo (0:ℝ) η):=
    ((radC.continuousOn.log (fun w hw=>ne_of_gt hw.1))).neg
  have Bopen:IsOpen B:=by
    change IsOpen ((rad ⁻¹' Ioo (0:ℝ) η)∩(depth ⁻¹' Ioi (max b l)∩chargedGaussianAngleProjection ⁻¹' c.target))
    rw [← Set.inter_assoc]
    exact (depthC.isOpen_inter_preimage (isOpen_Ioo.preimage radC) isOpen_Ioi).inter
      (c.open_target.preimage chargedGaussianAngleProjection.continuous)
  have take(w:E)(hw:w∈B):(depth w,y w)∈e.target:=by rw [et];exact ⟨(le_max_left _ _).trans_lt hw.2.1,mem_univ _⟩
  have same(w:E)(hw:w∈B):X w=(F w).val:=by
    have E₀:Es (rad w) (axisRead 0 w/ε) (ang w)=X w:=
      (scaled i ε (axisRead 0 w) (axisRead 1 w) (chargedGaussianAngleProjection w)).symm.trans (congrArg X (c30rTod5CanonicalTravelSlots.symm_apply_apply w))
    have mor:sg*time w=axisRead 0 w/ε:=by
      dsimp only [time]
      rw [show sg*(sg*axisRead 0 w/ε)=(sg*sg)*axisRead 0 w/ε by ring,s₂,one_mul]
    have yan:P.eval (sg*time w) (y w)=ang w:=by
      dsimp only [y]
      rw [←P.add,add_neg_cancel,P.zero]
    have good:Real.exp (-(depth w))=rad w:=by dsimp only [depth]; rw [neg_neg,Real.exp_log hw.1.1]
    have zz: (N.product (0,orbit w)).val=Es (rad w) 0 (y w):=by
      have a:=zero (depth w) ((le_max_right _ _).trans_lt hw.2.1) (y w)
      rw [good] at a
      exact a
    change X w=(N.product (time w,orbit w)).val
    rw [←E₀,N.flow,zz,fly (rad w) hw.1,yan,mor]
  have g: X=ᶠ[𝓝 z](fun w=>(F w).val):=(Bopen.eventually_mem zB).mono same
  have c0:ContDiff ℝ ∞ (axisRead (0:Ix4) : E→ℝ):=(axisRead 0).contDiff
  have c1:ContDiff ℝ ∞ (axisRead (1:Ix4) : E→ℝ):=(axisRead 1).contDiff
  have tc:ContMDiffAt STModel RModel ∞ time z:=
    ((contDiff_const.mul c0).div_const ε).contDiffAt.contMDiffAt
  have rd:0<rad z:=zB.1.1
  have rc:ContDiffAt ℝ ∞ rad z:=(contDiff_const.mul c1).contDiffAt
  have dc:ContMDiffAt STModel RModel ∞ depth z:=
    ((Real.contDiffAt_log.mpr rd.ne').comp z rc).neg.contMDiffAt
  have chartC:ContMDiffOn I₂ I₂ ∞ c.symm c.target:=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=I₂) (n:=∞) (chart_mem_atlas Ω i))
  have angles:ContMDiffAt STModel I₂ ∞ ang z:=
    (chartC.contMDiffAt (c.open_target.mem_nhds zB.2.2)).comp z
      chargedGaussianAngleProjection.contDiff.contDiffAt.contMDiffAt
  have move:ContMDiffAt STModel I₂ ∞ y z:=
    Psm.contMDiffAt.comp z (((contMDiffAt_const.mul tc).neg).prodMk angles)
  have orb:ContMDiffAt STModel CutModel ∞ orbit z:=
    (es.contMDiffAt (e.open_target.mem_nhds (take z zB))).comp z (dc.prodMk move)
  have Fc:ContMDiffAt STModel STModel ∞ (fun w=>(F w).val) z:=
    contMDiff_subtype_val.contMDiffAt.comp z (N.productSmooth.contMDiffAt.comp z (tc.prodMk orb))
  refine ⟨(same z zB).trans (by change (N.product (time z,orbit z)).val=_; rw [zt,org]),
    congrArg (fun w:ℝ×ℝ×Ω=>w.2.1) readz,zz,Fc.congr_of_eventuallyEq g,?_⟩
  filter_upwards [Bopen.eventually_mem zB] with w hw
  have pi:H.actualOrbitProjection (F w)=orbit w:=N.orbit _ _
  refine ⟨F w,same w hw,pi.symm ▸ e.map_target (take w hw),?_⟩
  rw [pi,show e (orbit w)=(depth w,y w) from e.right_inv (take w hw)]
  change Real.exp (-(-Real.log (rad w)))=rad w
  rw [neg_neg,Real.exp_log hw.1.1]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_actual_extreme_orbit_event_uses_its_original_normalized_receiver_with_the_same_open_radial_depth_and_smooth_physical_germ
