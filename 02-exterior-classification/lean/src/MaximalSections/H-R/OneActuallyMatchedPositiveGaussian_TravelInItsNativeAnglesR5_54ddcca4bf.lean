import C30RTod5TheSameFixedOrdinaryPositiveCapSuppliesItsExactGenuineAngularGramAndPhysicalTimeDerivativeForEachOriginalSwitchRoomR6
import C30RSeatEndsTheActualPositiveGravityGaussianPacketRecordsItsOwnFullRindlerFieldModelInTheVeryExteriorClockAndZeroSectionWhichEnterTheGlobalStationaryProduct
import C30RTod5TheUnmodifiedOrdinaryPositiveCollarKeepsItsOwnTimelikeCorotatingVelocityOnBothActualSignedCopiesR2
import C30RTod5TheOriginalOrdinaryGaussianFootScreenIsExactlyTheSameMeasuredAngularGramThatEntersItsPhysicalRindlerCapR4
import C30RTod5TheTwoNativeCapSpeedsOfARealExtremeEndUseTheirSingleActualAngularPhaseWithoutChangingEitherGeneratorR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- Specify the cap and the actual compensating angular flow once.
The strict timelike velocity before the switch comes from that
same original generator. Its width is uniform on the genuine compact
angle, and is not a choice of a new zero-time clock or Rindler ratio. -/
theorem c30rTod5_the_fixed_positive_ordinary_cap_keeps_its_original_measured_angular_screen_and_supplies_a_real_timelike_corotating_curve_on_its_whole_original_deep_end_with_its_original_vanishing_second_drift
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(tp:0<T)(kp:0<κ)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(ℓ:ℝ):
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    let σ:=orientedStationaryTime up 1
    (∀s>ℓ,∀y,(N₀.product (0,e.symm (s,y))).val=
      J ((κ/2)*(Real.exp (-s))^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))→
    ∃ (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)
      (P:C30RTod5ActualCommonCapAngularPhase X),
      X.Γ=(fun _=>1) ∧ X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V ∧
      P.action=D.P ∧ P.ang=σ ∧ P.drift=0 ∧ (∀y,X.W y=0) ∧
      ∃ w>0,∀s>ℓ,Real.exp (-s)<w→∀y,
        let curve (t:ℝ):M:=(N₀.product (t,e.symm (s,P.action.eval (-(P.ang*t)) y))).val
        H.g (curve 0) (velocity curve 0) (velocity curve 0)<0:=by
  classical
  letI:=ch
  intro J σ exactEvent
  obtain ⟨X,xΓ,xγ,xY,xW⟩:=
    c30rTod5_the_fixed_actual_ordinary_gaussian_produces_the_exact_original_rindler_cap_angular_fields
      R c D up T κ ch u V N model
  have modes:=model
  obtain ⟨localFields,man,_,_,_,_,_,_,pS,_,_,_,_,_,_,_,_,_,δ,dp,flight⟩:=modes
  letI:IsManifold PC ∞ ↥c.val:=man
  let P:=C30RTod5ActualCommonCapAngularPhase.fromOneOriginalAction X D.P pS σ xY xW
  have ss:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have st:∀s:ℝ,orientedStationaryTime up s=σ*s:=by intro t;cases up <;> simp [σ,orientedStationaryTime]
  let e₀ (i:↥c.val):OpenPartialHomeomorph ↥c.val Ω:=chartAt Ω i
  let X₀(i:↥c.val)(p:ℝ×ℝ×Ω):M:=J p.1 (p.2.1,(e₀ i).symm p.2.2)
  have localRoom (i:↥c.val):∃ d>0,∃ w>0,∀y∈(e₀ i).source, e₀ i y∈ball (e₀ i i) d →
      ∀ρ∈Ioo (0:ℝ) w,∀v:ℝ,
        let r:=(κ/2)*ρ^2
        let J₁ (z:E):M:=J (z 1) (z 0,(e₀ i).symm (z 2,z 3))
        let z:=c30rTod5CanonicalTravelSlots.symm (v,r,e₀ i y)
        r<δ ∧ MDifferentiableAt STModel STModel J₁ z ∧ restMassActualNativeSpacetimeTensorPull J₁ H.g z 0 0<0:=by
    obtain ⟨O,Oo,io,ot,e,ep,arm,jets,_⟩:=localFields i
    obtain ⟨d,dpos,inside,w,wp,price⟩:=
      c30rTod5_the_true_positive_gaussian_period_step_pays_timelikeness_at_every_original_material_time_on_one_fixed_deep_room
        H (X₀ i) κ T (orientedStationaryTime up T) σ e kp tp ep ss O Oo (e₀ i i) io arm
    let v:=Real.sqrt (2*min δ e/κ)
    have vp:0<v:=Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) (lt_min dp ep)) kp)
    refine ⟨d,dpos,min w v,lt_min wp vp,?_⟩
    intro y ys yr ρ ρw t r J₁ z
    have hρ:ρ<v:=ρw.2.trans_le (min_le_right _ _)
    have sq:ρ^2<v^2:=(sq_lt_sq.mpr (by rw [abs_of_pos ρw.1,abs_of_pos vp];exact hρ))
    have vd:v^2=2*min δ e/κ:=Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (le_min dp.le ep.le)) kp.le)
    have rlim:r<min δ e:=by
      change κ/2*ρ^2<_
      have t:=mul_lt_mul_of_pos_left (sq.trans_eq vd) (half_pos kp)
      rw [show κ/2*(2*min δ e/κ)=min δ e by field_simp] at t
      exact t
    have rp:0<r:=mul_pos (half_pos kp) (sq_pos_of_pos ρw.1)
    have z1:axisRead 1 z=r:=rfl
    have za:(actualSingleNullCollarRead z).2.2=e₀ i y:=rfl
    have zb:(actualSingleNullCollarRead z).1=r:=rfl
    have zIn:z∈actualSingleNullCollarRead ⁻¹' (Ioo (-e) e×ˢ((univ:Set ℝ)×ˢO)):=by
      refine ⟨⟨?_,?_⟩,mem_univ _,?_⟩
      · rw [zb];exact (neg_lt_zero.mpr ep).trans rp
      · rw [zb];exact rlim.trans_le (min_le_right _ _)
      · rw [za];exact inside (ball_subset_closedBall yr)
    have zEq:axisRead 1 z=κ*ρ^2/2:=z1.trans (by dsimp only [r];ring)
    have localSmooth:=((arm.1.2.2.2.1 z zIn).1).1.mdifferentiableAt (by simp)
    have neg:=price z ρ ⟨ρw.1,ρw.2.trans_le (min_le_left _ _)⟩ zEq (za.symm ▸ yr)
    exact ⟨rlim.trans_le (min_le_left _ _),localSmooth,neg⟩
  choose d dpos w wpos pay using localRoom
  let U(i:↥c.val):Set ↥c.val:=(e₀ i).source∩(e₀ i) ⁻¹' ball (e₀ i i) (d i)
  have Uo(i:↥c.val):IsOpen (U i):=(e₀ i).continuousOn.isOpen_inter_preimage (e₀ i).open_source isOpen_ball
  have inU(i:↥c.val):i∈U i:=⟨mem_chart_source Ω i,mem_ball_self (dpos i)⟩
  obtain ⟨A,cov⟩:=isCompact_univ.elim_finite_subcover U Uo
    (fun i _=>mem_iUnion.mpr ⟨i,inU i⟩)
  have lower(s:Finset ↥c.val):∃ε>0,∀i∈s,ε≤w i:=by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s q h=>
      obtain ⟨η,hη,W⟩:=h
      refine ⟨min η (w i),lt_min hη (wpos i),?_⟩
      intro k K
      rcases Finset.mem_insert.mp K with rfl|K
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (W k K)
  obtain ⟨η,ηp,ηw⟩:=lower A
  refine ⟨X,P,xΓ,xγ,rfl,rfl,rfl,xW,η,ηp,?_⟩
  intro s sl sh y curve
  let ρ:=Real.exp (-s)
  let r:=(κ/2)*ρ^2
  let v:ℝ:= -((2*s-Real.log (κ/2))/(2*κ))
  have rp:0<r:=mul_pos (half_pos kp) (sq_pos_of_pos (Real.exp_pos _))
  obtain ⟨i,ia,yi⟩:=mem_iUnion₂.mp (cov (mem_univ y))
  obtain ⟨rd,xd,neg⟩:=pay i y yi.1 yi.2 ρ
    ⟨Real.exp_pos _,sh.trans_le (ηw i ia)⟩ v
  have move:∀t v y,H.flow.eval (σ*t) (J r (v,y))=J r (v+t,D.P.eval t y):=by
    intro t v y
    rw [←st t]
    exact ((flight r ⟨(neg_lt_zero.mpr dp).trans rp,rd⟩ (v,y)).2.1 t).symm
  have eql:curve=(fun t:ℝ=>H.flow.eval t (J r (v,D.P.eval (-(σ*t)) y))):=by
    funext t
    change (N₀.product (t,e.symm (s,D.P.eval (-(σ*t)) y))).val=_
    rw [N₀.flow,exactEvent s sl]
  have result:=c30rTod5_the_real_unmodified_ordinary_band_has_timelike_time_one_velocity_from_its_same_rotating_gaussian_writer
    J D.P (e₀ i) r v σ ss y yi.1 move xd neg
  rw [eql]
  exact result.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_positive_ordinary_cap_keeps_its_original_measured_angular_screen_and_supplies_a_real_timelike_corotating_curve_on_its_whole_original_deep_end_with_its_original_vanishing_second_drift

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- From one actual registered positive-gravity clock and full
physical zero event, choose a single cap in its original angular
atlas. Its original old time direction, its exact physical motion
and the receiving Gaussian and signed ordinary angle ingredients
belong to that same cap. -/
theorem c30rTod5_the_same_actual_positive_gravity_clock_and_its_zero_cut_supply_its_one_original_cap_and_both_travel_inputs
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T κ:ℝ)(tp:0<T)(kp:0<κ)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ)
    (original e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ):
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    let σ:=orientedStationaryTime up 1
    ∀(time:M→ℝ)(write:ℝ→↥c.val→M),
    OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R c original up κ T ch J time write →
    (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y)→
    ∃ (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)
      (P:C30RTod5ActualCommonCapAngularPhase X),
      X.Γ=(fun _=>1) ∧ X.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V ∧
      P.action=D.P ∧ P.ang=σ ∧ P.drift=0 ∧
      (∀y,X.Y y=σ • mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) 0 (1:ℝ)) ∧ (∀y,X.W y=0) ∧
      ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2) ∧
      (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=
        J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y)) ∧
      (∃η>0,∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c.val,∀t,H.flow.eval t (J r v)=J r (v.1+σ*t,D.P.eval (σ*t) v.2)) ∧
      (∃w>0,∀s>l,Real.exp (-s)<w→∀y,
        let curve (t:ℝ):M:=(N₀.product (t,e.symm (s,P.action.eval (-(P.ang*t)) y))).val
        H.g (curve 0) (velocity curve 0) (velocity curve 0)<0) ∧
      (    ∀i:↥c.val,
      let e:=chartAt Ω i
      let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ e
      let J₀ (z:ℝ×ℝ×Ω):M:=J z.1 (z.2.1,e.symm z.2.2)
      let K:=actualSingleNullCollarRead
      ∃O:Set Ω,IsOpen O ∧ e i∈O ∧ O⊆e.target ∧ ∃δ>0,
        OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H J₀ κ T (orientedStationaryTime up T) δ O ∧
        ContDiffOn ℝ ∞ γ O ∧
        (∀z∈O,∀a b,γ z a b=γ z b a) ∧ (∀z∈O,∀a,a≠0→0<γ z a a) ∧
        (∀z:E,axisRead 1 z∈Ioo (0:ℝ) δ → (K z).2.2∈O →
          let g:=restMassActualNativeSpacetimeTensorPull (J₀∘K) H.g (gncActualRadialFoot z)
          positiveGaussianCoframeFoot κ (g 2 2) (g 2 3) (g 3 3)=
            c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (K z).2.2)) ∧
        ∀β∈e.target,
          let move(t:ℝ×Ω):Ω:=e (D.P.eval (σ*t.1) (e.symm t.2))
          HasFDerivAt move (fderiv ℝ move (0,β)) (0,β) ∧
            fderiv ℝ move (0,β) (1,0)=mfderiv PC PC e (e.symm β) (X.Y (e.symm β))):=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  intro J σ time write physical exactZero
  have event(s:ℝ)(hs:s>l)(y:↥c.val):(N₀.product (0,e.symm (s,y))).val=
      J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y):=
    (exactZero s hs y).trans (physical.2.2.2.2 s y)
  obtain ⟨X,P,xΓ,xγ,pP,pang,pdr,xW,old⟩:=
    c30rTod5_the_fixed_positive_ordinary_cap_keeps_its_original_measured_angular_screen_and_supplies_a_real_timelike_corotating_curve_on_its_whole_original_deep_end_with_its_original_vanishing_second_drift
      N₀ R c D up T κ tp kp ch u V N model e l event
  have xY:∀y,X.Y y=σ • mfderiv RModel PC (fun t:ℝ=>D.P.eval t y) 0 (1:ℝ):=by
    intro y
    have Y:=P.angRead y
    rwa [pP,pang] at Y
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  have motion:∃η>0,∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c.val,∀t,H.flow.eval t (J r v)=J r (v.1+σ*t,D.P.eval (σ*t) v.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,ηp,move⟩:=model
    refine ⟨η,ηp,?_⟩
    intro r hr v t
    have e:orientedStationaryTime up (σ*t)=t:=by cases up <;> simp [σ,orientedStationaryTime]
    have q:=((move r ⟨(neg_lt_zero.mpr ηp).trans hr.1,hr.2⟩ v).2.1 (σ*t)).symm
    rwa [e] at q
  exact ⟨X,P,xΓ,xγ,pP,pang,pdr,xY,xW,ps,event,motion,old,
    c30rTod5_every_actual_ordinary_positive_cap_receiving_room_gets_the_same_gaussian_foot_and_exact_signed_angular_time_derivative
      R c D up T κ ch u V N model X xγ xY⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_positive_gravity_clock_and_its_zero_cut_supply_its_one_original_cap_and_both_travel_inputs
