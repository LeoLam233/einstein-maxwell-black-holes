import C30RTod5TheSameActualChargedExtremeMetricOnEveryPositiveRatioPaysItsFullJointScaleAndParameterTwoJetAndTemporalReservesR3
import C30RTod5TheExtremeUnitRatioTimeMinusDriftGivesTheSameUnscaledPhysicalTimeLegAtEveryTrueTimeAndEveryCanonicalParameterR3
import C30RTod5TheSameActualNormalizedExtremeEndOfTheNativeOldBookPaysItsWholeOriginalLogarithmicJacobiLapseTraceR4

namespace EMClassification.Tod4
open Set Filter Function C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- Each true unscaled radius is read at unit ratio and the correspondingly
rescaled time in the original charged Gaussian. One finite original angle
cover therefore pays the unscaled timelike line of the unchanged stationary
graph before the filling, parameter, time, or graph is chosen. -/
theorem c30rTod5_the_original_charged_extreme_cap_has_one_unscaled_timelike_contact_room_at_all_parameters_and_all_true_times
    {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
    (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)
    (up:Bool)(T:ℝ)(tp:0<T)(per:∃t>0,∀y∈c.val,P t y=y)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(p:ℝ×↥c.val)→TVec (V p))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (write:ℝ→↥c.val→M)(trace:↥c.val→ℝ×ℝ×ℝ)
    (limits:∀y,Tendsto (fun v:ℝ=>let p:=write v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (trace y))):
    letI:=ch
    letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace I₂ y)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D J write ch A Γ W Φ→
    (∀ᶠ t in atTop,∀y,write t y=J (Γ y*Real.exp (-t)) (-Real.exp t,Φ (y,t)))→
    ∃d>0,∀s∈Icc (0:ℝ) 1,∀r∈Ioo (0:ℝ) d,∀t:ℝ,∀y:↥c.val,∃i:↥c.val,y∈(chartAt Ω i).source ∧
      let q:=originalChargedNativePhaseVector (t,r,(chartAt Ω i) y)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ 1
      let w:=mfderiv I₂ I₂ (chartAt Ω i) y (W y)
      let v:=mfderiv NativeSpaceTimeModel STModel X q (originalSharpExtremeTimeMinusDriftTangent r w)
      c30rGlobalSharpTensor Qe s (X q) v v<0:=by
  classical
  letI:ChartedSpace Ω ↥c.val:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  obtain ⟨x,hx⟩:=c.property
  have eq:connectedComponent x=c.val:=hx
  have comp:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
  letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (eq ▸ comp.2.1)
  intro J A Γ W Φ actual event
  obtain ⟨rooms,gs,gp,pde,bal,pinv,rad,rW,φS,φ0,φcurve,φadd,φΓ,φiso,φper,φmodel,comm,wr⟩:=actual
  let w:=fun (i:↥c.val) (a:Ω)=>chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω i).symm) a
  let d:=fun i:↥c.val=>(A i).d/2
  have dp(i:↥c.val):0<d i:=half_pos (A i).positive.2
  apply c30rTod5_the_actual_compact_extreme_angular_body_has_its_uniform_unscaled_timelike_travel_at_all_parameters_and_all_times
    (c30rGlobalSharpTensor Qe) J Γ Φ W d dp w
  · intro i y src window
    exact rW i y src (Metric.closedBall_subset_ball (half_lt_self (A i).positive.2) window)
  · intro i
    let K:Set (ℝ×Ω):=({1}:Set ℝ)×ˢMetric.closedBall (chartAt Ω i i) (d i)
    have Kc:IsCompact K:=isCompact_singleton.prod (isCompact_closedBall _ _)
    have Ksub:K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d:=by
      intro p hp
      have p₁:p.1=1:=mem_singleton_iff.mp hp.1
      exact ⟨show 0<p.1 from p₁.symm ▸ (zero_lt_one: (0:ℝ)<1),
        Metric.closedBall_subset_ball (half_lt_self (A i).positive.2) hp.2⟩
    obtain ⟨η,ηp,ν,νp,l,lp,m,mp,C,C0,pay⟩:=
      c30rTod5_the_same_charged_corotating_gaussian_metric_and_actual_three_zero_traces_pay_the_extreme_raw_clock_and_full_two_jet_before_any_parameter_scale_or_graph_is_chosen
        adm Qe aeq beq teq R c up per T tp D ch u V N model cycles A rooms Γ gs gp pde rad
        W Φ rW φS φ0 φcurve φadd φΓ φiso φper pinv comm φmodel write trace event limits i K Kc Ksub
    refine ⟨η,ηp,?_⟩
    intro r hr s ss t a ha
    let z:=originalChargedNativePhaseVector (t,1,a)
    have dz:axisRead 1 z=1:=by
      simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have az:chargedGaussianAngleProjection z=a:=by
      ext <;> simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,
        chargedGaussianAngleProjection,axisRead,eAxis]
    have hz:((axisRead 1).prod chargedGaussianAngleProjection) z∈K:=by
      change (axisRead 1 z,chargedGaussianAngleProjection z)∈K
      rw [dz,az]
      exact ⟨mem_singleton _,ha⟩
    have k:=
      (pay r hr s ss z hz).2.2.1
    rw [dz,az] at k
    exact lt_of_le_of_lt k (neg_neg_of_pos mp)


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_charged_extreme_cap_has_one_unscaled_timelike_contact_room_at_all_parameters_and_all_true_times
