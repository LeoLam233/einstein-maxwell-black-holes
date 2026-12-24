import C30RTod5BothTrueMixedRealizationsOfTheSameSelectedFiniteEndPayTheNativeOldJacobiTraceAtEveryOriginalCorotatingMarkR2
import C30RTod5TheSameGenuineMixedNearAngleIsSmoothThroughItsActualPositiveZeroEventsAndItsOriginalLogarithmicOrbitInverseR2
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
variable {M S C D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C][CompactSpace C][PreconnectedSpace C][Nonempty C]
  [TopologicalSpace D]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

theorem c30rTod5_either_actual_mixed_finite_end_of_this_same_old_book_pays_its_whole_normalized_native_Jacobi_trace_without_assuming_a_smooth_virtual_marking
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(unit:N.a=1)(Qe:ActualNormalizedErnstPotentials H)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
    {f:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N f k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×C))(mark:C≃ₜD)(J:A×D→M)(P:StationaryFlow C)
    (κ T a l s₀ B η:ℝ)(kp:0<κ)(Tp:0<T)(B0:0≤B)(ηp:0<η)
    (period:∀y,P.eval T y=y)(pc:Continuous (fun p:ℝ×C=>P.eval p.1 p.2))
    (A₀:∀i:D,OriginalCountedPhysicalRindlerPatch H J κ i):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let S:=restMassActualOriginalGraphSection H τ N f
    let motion:=fun p:ℝ×D=>mark (P.eval p.1 (mark.symm p.2))
    e.target=Ioi a×ˢ(univ:Set C)→ContMDiffOn PC CutModel ∞ e.symm e.target→
    ContMDiffOn CutModel PC ∞ e e.source→
    (∀p∈truePositiveNormalSquare η,∀s:ℝ,
      (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
      J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),motion (s,y))=H.flow.eval s (J (p,y)))→
    (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=J ((Real.exp (-s),Real.exp (-s)),mark y))→
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(phase:C30RTod5ActualCommonCapAngularPhase X),
    C30RTod5ActualOldInnerPhysicalTravel N e l κ X phase→phase.action=P→phase.ang=1→
    ContMDiff CutModel RModel ∞ f→ContMDiff CutModel STModel ∞ S→
    (∀q:Q,c30rTod5CofinalNativeMaximalAt N Qe 1 q (c30rNativeHeight H f q))→
    (∀q:Q,∀v:TangentSpace CutModel q,let w:=mfderiv CutModel STModel S q v;0≤H.g (S q) w w)→
    (∀q∈e.source,s₀≤(e q).1→|f q|≤B)→
    ∀ε>0,∃d:ℝ,∀q∈e.source,d<(e q).1→|K.N q|<ε:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro S motion target eis es act Jzero X phase travel phaseP phaseT fs Ss law sp ub
  have travel':C30RTod5ActualOldInnerPhysicalTravel N e (max l s₀) κ X phase:=by
    obtain ⟨w,wp,pay⟩:=travel
    exact ⟨w,wp,fun s hs hr y=>pay s (lt_of_le_of_lt (le_max_left _ _) hs) hr y⟩
  obtain ⟨b,ba,bl,roof⟩:=c30rTod5_the_same_selected_positive_old_cap_supplies_the_real_corotating_height_of_its_actual_spacelike_section
    N e a (max l s₀) κ kp target X phase travel' eis
  have Bnd:∀p∈Ioi b×ˢ(univ:Set C),|(f∘e.symm) p|≤B:=by
    intro p hp
    have mem:p∈e.target:=target.symm ▸ ⟨ba.trans hp.1,hp.2⟩
    have d:(e (e.symm p)).1=p.1:=congrArg Prod.fst (e.right_inv mem)
    apply ub (e.symm p) (e.map_target mem)
    rw [d]
    exact (le_max_right _ _).trans (bl.le.trans hp.1.le)
  obtain ⟨h,hs,hb,_,fw,bw,_⟩:=roof f B B0 fs Bnd (fun p _ v=>sp (e.symm p) v)
  have bf(s:ℝ)(hs:b<s)(y:C):
    h (s,P.eval (f (e.symm (s,y))) y)=f (e.symm (s,y)):=by
    simpa only [phaseP,phaseT,one_mul,Function.comp_apply] using fw (show (s,y)∈Ioi b×ˢ(univ:Set C) from ⟨hs,mem_univ _⟩)
  have br(s:ℝ)(hs:b<s)(y:C):
    f (e.symm (s,P.eval (-h (s,y)) y))=h (s,y):=by
    simpa only [phaseP,phaseT,one_mul,Function.comp_apply] using bw (show (s,y)∈Ioi b×ˢ(univ:Set C) from ⟨hs,mem_univ _⟩)
  have mc:Continuous motion:=mark.continuous.comp (pc.comp (continuous_fst.prodMk (mark.symm.continuous.comp continuous_snd)))
  have id₀:∀y,motion (0,y)=y:=fun y=>by simp [motion,P.zero]
  have per:∀y,motion (T,y)=y:=fun y=>by simp [motion,period]
  let g:=Real.exp (κ*T)
  have gp:1<g:=Real.one_lt_exp_iff.mpr (mul_pos kp Tp)
  have ret:∀p∈truePositiveNormalSquare η,(g*p.1,p.2/g)∈truePositiveNormalSquare η→∀y,
      H.flow.eval T (J (p,y))=J ((g*p.1,p.2/g),y):=by
    intro p hp hq y
    have r:(Real.exp (κ*T)*p.1,Real.exp (-(κ*T))*p.2)=(g*p.1,p.2/g):=by
      simp only [g,Real.exp_neg,div_eq_mul_inv,mul_comm]
    rw [←r] at hq
    exact (act p hp T hq y).symm.trans (by rw [r,per y])
  let ζ:=fun p:ℝ×C=>P.eval (f (e.symm p)) p.2
  refine c30rTod5_the_true_local_regular_finite_lapse_readings_well_inside_their_own_angular_rooms_are_uniform_on_the_complete_original_logarithmic_end e ζ K.N ?_
  intro ε ep y
  let A₁:=c30rTod5RestrictTheActualMixedAngularReceiverToItsOwnNear (A₀ (mark y))
  have aS:=c30rTod5_the_actual_mixed_near_angle_inverse_is_smooth_from_its_positive_material_diagonal_and_same_original_logarithmic_product
    N e mark J κ l a (mark y) (A₀ (mark y)) target es Jzero
  obtain ⟨W⟩:=
      the_true_wholly_or_partly_attained_mixed_rim_owns_its_signed_canonical_deformed_metric_and_its_entire_native_word_prices_on_one_and_the_same_physical_room
        H adm Qe qa qb qψ J κ T η kp Tp ηp motion mc id₀ per act (mark y) A₁
  obtain ⟨U,_,_,_,refl,native,wedge⟩:=
    c30rTod6_the_same_actual_mixed_return_gives_its_one_signed_physical_metric_both_the_temporal_open_room_and_native_positive_jet_room_at_all_physical_parameters_without_a_second_angular_chart
      H J adm Qe κ T g η gp ηp (mark y) A₁ W ret
  exact c30rTod5_the_same_original_wholly_or_partly_attained_positive_end_pays_its_old_Jacobi_trace_at_the_true_mixed_mark_from_its_actual_meridian_without_a_separate_reflected_graph
    adm N unit Qe K tag e mark J P κ b η B kp ηp B0 P.zero P.add y A₁ W U aS mc act
    (fun s h y=>Jzero s (lt_of_le_of_lt (le_max_left _ _) (bl.trans h)) y)
    (wedge 1 1 zero_lt_one zero_lt_one) native refl fs Ss law sp h hs hb bf br ε ep

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_either_actual_mixed_finite_end_of_this_same_old_book_pays_its_whole_normalized_native_Jacobi_trace_without_assuming_a_smooth_virtual_marking
