import C30RTod5TheActualOldExtremeGraphFamilySuppliesItsOwnUniformPressureChordsOnTheVerySameNativeDifferenceQuotientRadiiR2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix ContinuousLinearMap TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "J" => ActualGraphFullJet

private theorem tod5_same_original_field_does_not_change_its_holder_bound_under_literal_local_agreement
    {B:Set V}{f g:V→ℝ}{α C:ℝ}(eq:EqOn f g B)(h:ActualGraphLocalScalarHolderBound B α C g):
    ActualGraphLocalScalarHolderBound B α C f:=by
  refine ⟨fun x hx=>?_,fun x hx y hy=>?_⟩
  · rw [eq hx]
    exact h.1 x hx
  · rw [eq hx,eq hy]
    exact h.2 x hx y hy

set_option maxHeartbeats 1900000 in
/-- A real charged end supplies one local Hölder modulus for the
actual graph slopes, without passing to a smooth zero-scale metric.
The only extension is the standard Lipschitz extension in the
interior estimate: at every tested jet and all compact tests it is
literally the same old graph on its original physical ball. -/
theorem c30rTod5_the_real_old_extreme_roof_family_owns_a_uniform_first_holder_jet_from_its_true_indexed_physical_maximal_equations
    {I:Type*}(G:I→Cov2)(u:I→V→ℝ)
    (W K:Set E)(Wo:IsOpen W)(KW:K⊆W)(Kv:Convex ℝ K)(x:V)(d R m B δ:ℝ)
    (dp:0<d)(R0:0≤R)(mp:0<m)(B0:0≤B)(δp:0<δ)
    (gs:∀a,ContDiffOn ℝ ∞ (G a) W)
    (pay:∀a,∀z∈K,‖G a z‖≤B ∧ ‖(G a z)⁻¹‖≤B ∧ (G a z).det≤ -δ ∧
      ‖fderiv ℝ (G a) z‖≤B ∧ ‖c30rTod5PhysicalOriginalTimeMatrix (G a) z‖≤B ∧
      ‖fderiv ℝ (c30rTod5PhysicalOriginalTimeMatrix (G a)) z‖≤B)
    (lor:∀a,∀z∈K,(G a z).transpose=G a z ∧ G a z 0 0<0 ∧
      ∃L:E≃L[ℝ]E,∀v w,actualFillingPair4 (G a z) v w=graphMinkowskiPair (L v) (L w))
    (uc:∀a,ContDiffOn ℝ 1 (u a) (ball x d))
    (ub:∀a,∀y∈ball x d,‖fderiv ℝ (u a) y‖≤R)
    (atK:∀a,∀y∈ball x d,
      actualGraphFullJetDisplay (u a) y∈c30rTod5MeasuredPhysicalPressureChamber (G a) K R m)
    (weak:∀a (φ:V→ℝ),ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆ball x d→
      (∫y,stationaryGraphWeakIntegrand
        (fun z i=>actualGraphVerticalFrozenJetFlux (G a) i.succ (actualGraphFullJetDisplay (u a) z))
        (fun z=>actualGraphVerticalOriginalLowerSource (G a) (actualGraphFullJetDisplay (u a) z)) φ y)=0):
    ∃r>0,∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∀a i,
      ActualGraphLocalScalarHolderBound (ball x r) α C (chartDirectional (endUnitAxis i) (u a)):=by
  classical
  let L:NNReal:=⟨R,R0⟩
  let d₁:=d/2
  have d₁p:0<d₁:=half_pos dp
  have d₁d:d₁<d:=half_lt_self dp
  have Lon(a:I):LipschitzOnWith L (u a) (ball x d):=by
    apply (convex_ball x d).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
    · intro y h
      exact ((uc a).contDiffAt (isOpen_ball.mem_nhds h)).differentiableAt (by simp)
    · exact ub a
  choose v vL eq using fun a=>(Lon a).extend_real
  let U:Opens V:=⟨ball x d,isOpen_ball⟩
  have en:closedBall x d₁⊆ball x d:=closedBall_subset_ball d₁d
  have eg(a:I)(y:V)(hy:y∈ball x d):u a=ᶠ[𝓝 y]v a:=
    (isOpen_ball.eventually_mem hy).mono (fun z h=>eq a h)
  have jets(a:I)(y:V)(hy:y∈ball x d):
      actualGraphFullJetDisplay (u a) y=actualGraphFullJetDisplay (v a) y:=by
    unfold actualGraphFullJetDisplay
    rw [(eg a y hy).self_of_nhds,(eg a y hy).fderiv_eq]
  have vc(a:I):ContDiffOn ℝ 1 (v a) U:=(uc a).congr (fun y hy=>(eq a hy).symm)
  have vk(a:I)(y:V)(hy:y∈closedBall x d₁):
      actualGraphFullJetDisplay (v a) y∈c30rTod5MeasuredPhysicalPressureChamber (G a) K R m:=by
    rw [←jets a y (en hy)]
    exact atK a y (en hy)
  let P(a:I)(i:Ix3):J→ℝ:=actualGraphVerticalFrozenJetFlux (G a) i.succ
  let H(a:I):J→ℝ:=actualGraphVerticalOriginalLowerSource (G a)
  have vweak(a:I)(φ:V→ℝ)(sm:ContDiff ℝ ∞ φ)(sp:tsupport φ⊆ball x d₁):
      (∫y,stationaryGraphWeakIntegrand (fun z i=>P a i (actualGraphFullJetDisplay (v a) z))
        (fun z=>H a (actualGraphFullJetDisplay (v a) z)) φ y)=0:=by
    have hsp:tsupport φ⊆ball x d:=sp.trans (ball_subset_ball d₁d.le)
    have hc:HasCompactSupport φ:=(isCompact_closedBall x d).of_isClosed_subset (isClosed_tsupport φ)
      (hsp.trans ball_subset_closedBall)
    rw [←weak a φ sm hc hsp]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    by_cases yU:y∈ball x d
    · simp only [stationaryGraphWeakIntegrand,P,H,jets a y yU]
    · have off:y∉tsupport φ:=fun hy=>yU (ball_subset_ball d₁d.le (sp hy))
      simp [stationaryGraphWeakIntegrand,fderiv_of_notMem_tsupport ℝ off,image_eq_zero_of_notMem_tsupport off]
  obtain ⟨D,dP⟩:=c30rTod5_the_original_pressure_at_any_one_bounded_slope_has_one_uniform_lipschitz_price_in_every_true_physical_event_buffer
    (univ:Set I) G W K Wo KW Kv B R δ B0 δp (fun a _=>gs a) (fun a _ z hz=>
      ⟨(pay a z hz).1,(pay a z hz).2.2.1,(pay a z hz).2.2.2.1⟩)
  have unit(a:I)(z:E)(hz:z∈K):IsUnit (G a z).det:=
    isUnit_iff_ne_zero.mpr ((pay a z hz).2.2.1.trans_lt (neg_lt_zero.mpr δp)).ne
  obtain ⟨r,rp,r1,rd,seg⟩:=c30rTod5_all_original_small_extreme_difference_quotients_take_their_chords_in_one_genuine_positive_pressure_chamber_of_the_same_graph
    (univ:Set I) G v L D (fun a _=>vL a) K Kv x d₁ R m d₁p mp dP
    (fun a _ z hz=>⟨unit a z hz,(lor a z hz).2.1,(lor a z hz).2.2⟩) (fun a _=>vk a)
  let Kₐ(a:I):Set J:=c30rTod5MeasuredPhysicalPressureChamber (G a) K R (m/2)
  have kin(a:I)(y:V)(hy:y∈closedBall x d₁):actualGraphFullJetDisplay (v a) y∈Kₐ a:=
    ⟨(vk a y hy).1,(vk a y hy).2.1,(half_lt_self mp).le.trans (vk a y hy).2.2⟩
  obtain ⟨C,C0,ell,ellp,cc⟩:=
    c30rTod5_the_real_extreme_metric_family_supplies_all_of_its_own_actual_uniform_indexed_coefficient_prices_on_its_true_buffered_chambers
      (univ:Set I) G W K Wo KW B R δ (m/2) B0 δp (half_pos mp)
      (fun a _=>gs a) (fun a _=>pay a)
      (fun a _ z hz=>⟨(lor a z hz).1,(lor a z hz).2.2⟩)
  have fields(a:I): (∀i:Ix3,ContinuousOn (P a i) (Kₐ a)) ∧ ContinuousOn (H a) (Kₐ a):=by
    refine ⟨fun i q hq=>?_,fun q hq=>?_⟩
    · exact (((cc a (mem_univ a)).2.2 q hq).1 i.succ).1.continuousAt.continuousWithinAt
    · exact ((cc a (mem_univ a)).2.2 q hq).2.1.continuousAt.continuousWithinAt
  have jc(a:I):ContinuousOn (actualGraphFullJetDisplay (v a)) (closedBall x d₁):=
    ((actualGraph_full_jet_local_regular U U.isOpen (v a) 0 (by simpa using vc a)).continuousOn).mono en
  have iP(a:I)(i:Ix3):IntegrableOn (fun y=>P a i (actualGraphFullJetDisplay (v a) y)) (closedBall x d₁) volume:=
    (((fields a).1 i).comp (jc a) (kin a)).integrableOn_compact (isCompact_closedBall _ _)
  have iH(a:I):IntegrableOn (fun y=>H a (actualGraphFullJetDisplay (v a) y)) (closedBall x d₁) volume:=
    ((fields a).2.comp (jc a) (kin a)).integrableOn_compact (isCompact_closedBall _ _)
  obtain ⟨α,A,αp,α1,A0,hölder⟩:=actualGraph_indexed_true_pressure_produces_common_native_first_holder_jet
    P H v L vL x r d₁ ell C rp r1 rd ellp C0 Kₐ
    (fun a i q hq=>((cc a (mem_univ a)).2.2 q hq).1 i.succ |>.1)
    (fun a i=>(cc a (mem_univ a)).1 i.succ)
    (fun a q hq=>((cc a (mem_univ a)).2.2 q hq).2.1)
    (fun a=>(cc a (mem_univ a)).2.1)
    (fun a i q hq=>((cc a (mem_univ a)).2.2 q hq).1 i.succ |>.2)
    (fun a q hq=>((cc a (mem_univ a)).2.2 q hq).2.2.1)
    (fun a q hq=>((cc a (mem_univ a)).2.2 q hq).2.2.2)
    (fun a=>seg a (mem_univ a)) iP iH vweak
  refine ⟨r/2,half_pos rp,α,A,αp,α1,A0,?_⟩
  intro a i
  have inside:ball x (r/2)⊆ball x d:=ball_subset_ball (by linarith only [rp,rd,d₁d])
  apply tod5_same_original_field_does_not_change_its_holder_bound_under_literal_local_agreement _ (hölder a i)
  intro y hy
  exact congrArg (fun f:V→L[ℝ]ℝ=>f (endUnitAxis i)) (eg a y (inside hy)).fderiv_eq

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_old_extreme_roof_family_owns_a_uniform_first_holder_jet_from_its_true_indexed_physical_maximal_equations
