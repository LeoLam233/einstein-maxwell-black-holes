import C30RTod5TheSameTruePositiveOrdinaryCountedGaussianAndItsOwnOldCorotatingGraphPayTheNativeJacobiTraceAtEveryOriginalMarkR2
import C30RTod5EverySelectedPositiveFiniteCapRegraphsTheSameActualOldSectionInItsOwnFixedCorotatingAngleAtAllTimesR4
import C30RTod6OneAndTheSameOriginalPositiveGravityWriterAndItsOneCanonicalSignedPhysicalMetricPayTheCompleteClosedParameterLorentzRoomAndNativeConvexJetChamberTogether

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
local notation "PC" => (RModel.prod I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod5_the_same_true_normalized_ordinary_positive_gravity_end_carries_the_whole_native_old_Jacobi_lapse_trace_with_its_original_old_cap
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(unit:N.a=1)(Qe:ActualNormalizedErnstPotentials H)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    {f:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N f k)(tag:K.hasNativeWindows)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][PreconnectedSpace ↥c.val][Nonempty ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(Tp:0<T)(kp:0<κ)
    (ch:ChartedSpace A ↥c.val)(u:↥c.val→ℝ)(Vg:ℝ×↥c.val→M)(n:(p:ℝ×↥c.val)→TVec (Vg p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u Vg n κ)
    (e:OpenPartialHomeomorph Q (ℝ×↥c.val))(a l s₀ B η:ℝ)(B0:0≤B)(ηp:0<η):
    letI:=ch
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (Vg w,r • n w)
    let σ:=orientedStationaryTime up 1
    let S:=restMassActualOriginalGraphSection H τ N f
    e.target=Ioi a×ˢ(univ:Set ↥c.val)→ContMDiffOn PC CutModel ∞ e.symm e.target→
    (∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c.val,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,D.P.eval (σ*t) v.2))→
    (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)
      (phase:C30RTod5ActualCommonCapAngularPhase X),
    C30RTod5ActualOldInnerPhysicalTravel N e l κ X phase→phase.action=D.P→phase.ang=σ→
    ContMDiff CutModel RModel ∞ f→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H f q))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    (∀q∈e.source,s₀≤(e q).1→|f q|≤B)→
    ∀ε>0,∃d:ℝ,∀q∈e.source,d<(e q).1→|K.N q|<ε:=by
  letI:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro J σ S target es travelJ Jzero X phase travel phaseP phaseσ fs Ss law sp ub
  have travel':C30RTod5ActualOldInnerPhysicalTravel N e (max l s₀) κ X phase:=by
    obtain ⟨w,wp,pay⟩:=travel
    exact ⟨w,wp,fun s hs hr y=>pay s (lt_of_le_of_lt (le_max_left _ _) hs) hr y⟩
  obtain ⟨b,ba,bl,roof⟩:=c30rTod5_the_same_selected_positive_old_cap_supplies_the_real_corotating_height_of_its_actual_spacelike_section
    N e a (max l s₀) κ kp target X phase travel' es
  have Bnd:∀p∈Ioi b×ˢ(univ:Set ↥c.val),|(f∘e.symm) p|≤B:=by
    intro p hp
    have mem:p∈e.target:=target.symm ▸ ⟨ba.trans hp.1,hp.2⟩
    have d:(e (e.symm p)).1=p.1:=congrArg Prod.fst (e.right_inv mem)
    apply ub (e.symm p) (e.map_target mem)
    rw [d]
    exact (le_max_right _ _).trans (bl.le.trans hp.1.le)
  obtain ⟨h,hs,hb,_,fw,bw,_⟩:=roof f B B0 fs Bnd (fun p _ v=>sp (e.symm p) v)
  have bf(s:ℝ)(hs:b<s)(y:↥c.val):
    h (s,D.P.eval (σ*f (e.symm (s,y))) y)=f (e.symm (s,y)):=by
    simpa only [phaseP,phaseσ,Function.comp_apply] using fw (show (s,y)∈Ioi b×ˢ(univ:Set ↥c.val) from ⟨hs,mem_univ _⟩)
  have br(s:ℝ)(hs:b<s)(y:↥c.val):
    f (e.symm (s,D.P.eval (σ*(-h (s,y))) y))=h (s,y):=by
    simpa only [phaseP,phaseσ,Function.comp_apply] using bw (show (s,y)∈Ioi b×ˢ(univ:Set ↥c.val) from ⟨hs,mem_univ _⟩)
  have act:=c30rTod6_a_single_original_ordinary_positive_gravity_writer_and_a_single_signed_sharp_metric_pay_both_the_temporal_open_room_and_full_native_pressure_at_every_physical_parameter_and_both_null_units
    adm Qe qa qb qψ R c up T Tp D ch u Vg n κ kp model
  let ζ:=fun p:ℝ×↥c.val=>D.P.eval (σ*f (e.symm p)) p.2
  refine c30rTod5_the_true_local_regular_finite_lapse_readings_well_inside_their_own_angular_rooms_are_uniform_on_the_complete_original_logarithmic_end e ζ K.N ?_
  intro ε ep y
  obtain ⟨A₁,W,U,cU,UW,_,refl,native,wedge⟩:=act y
  have μp:0<Real.sqrt (κ/2):=Real.sqrt_pos.mpr (half_pos kp)
  exact c30rTod5_the_actual_ordinary_positive_end_pays_the_same_native_old_Jacobi_lapse_at_its_own_angular_mark_with_no_extra_regular_graph
    adm N unit Qe K tag e J D.P up κ T b η B kp ηp B0 model.2.2.2.2.2.2.2.2.1 D.P.zero D.P.add
    y A₁ W U travelJ (fun s h y=>Jzero s (lt_of_le_of_lt (le_max_left _ _) (bl.trans h)) y)
    cU UW (wedge _ _ μp (inv_pos.mpr μp)) native refl fs Ss law sp h hs hb bf br ε ep

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_normalized_ordinary_positive_gravity_end_carries_the_whole_native_old_Jacobi_lapse_trace_with_its_original_old_cap
