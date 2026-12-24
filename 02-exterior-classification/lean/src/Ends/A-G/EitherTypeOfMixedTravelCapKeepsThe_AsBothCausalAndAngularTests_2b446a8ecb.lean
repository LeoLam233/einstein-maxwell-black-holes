import C30RSeatEndsTheAngularScreenOfTheVeryMixedCapAlreadySelectedOnTheOldAndNewFillingsIsTheActualForwardMetricInAnyOfItsMeasuredReceiversR2
import C30RTod5BothRealCapDriftsPayTheirOwnAngularVolumeCancellationInEachSameSelectedReceivingChart
import C30RTod5TheOriginalMixedCapKeepsItsIntrinsicPhysicalShapeUnderTheSameAllTimeMarkedActionBeforeThePureCapBarrierIsTestedR7
import C30RTod5EachExactChosenInnerCapHasItsPhysicalOldTrajectoryAndAUniformActiveBandOnItsOwnFiniteReceivingRoomsR3
import C30RTod5EitherActuallyMatchedMixedClockOwnsOneIdenticalMarkedPhysicalCapWithItsExactOldFlightAndAllNativeSwitchAnglesR2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Finite I]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H
local notation "Idx"=>Option I
local notation "Ang"=>C30RTod5SharpRimAngle Y
local notation "Aw"=>(Σ j:Idx,Ang j)

/-- The original writer, the unchanged diagonal event and the cap metric in
its actual receiving angles, retained before the cap is installed. -/
def OriginalCurrentlyChosenMixedTravelCapReadsItsOwnActualFourDimensionalRindlerWriter
 (N:RestActualOriginalPhysicalEndReceipt H τ)(i:I)
 (e:OpenPartialHomeomorph Q (ℝ×Y i))(l:ℝ){K:Type*}[TopologicalSpace K]
 (mark:Y i≃ₜK)(P:StationaryFlow (Y i))(ch:ChartedSpace Ω (Y i))(κ:ℝ):
 letI:=ch
 ∀X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i),C30RTod5ActualCommonCapAngularPhase X→
     (Y i→OpenPartialHomeomorph (Y i) Ω)→Prop:=
 letI:=ch
 fun X phase a=>
 ∃(η:ℝ)(G:Ω×K→M)(A:∀k:K,OriginalCountedPhysicalRindlerPatch H G κ k),
     0<κ ∧ 0<η ∧ OriginalFiniteTrueAllTimeRindlerAtlas H G κ ∧
     (∀s>l,∀y,(N.product (0,e.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y)) ∧
     (∀s p,p∈truePositiveNormalSquare η→clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→
       ∀y,H.flow.eval s (G (p,mark y))=G (clockedOriginalNormalMove κ s p,mark (P.eval s y))) ∧
     phase.action=P ∧ phase.ang=1 ∧ phase.drift=0 ∧ (∀y,X.Γ y=1) ∧
     (∀j,(a j).source=mark ⁻¹' (A (mark j)).near ∧ (∀y,a j y=(A (mark j)).θ (mark y)) ∧
       (∀b,(a j).symm b=mark.symm ((A (mark j)).θ.symm b))) ∧
     ∀k:K,∀y:Y i,mark y∈(A k).near→let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A k).θ
       X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A k).g (θ y)).bilinearComp (mfderiv PC PC θ y) (mfderiv PC PC θ y)

set_option maxHeartbeats 0 in
theorem c30r_the_single_mixed_original_end_chooses_its_unaltered_travel_and_cancelled_cap_together_with_the_original_writer_and_actual_tensor_on_its_same_receiving_chart
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    {old:ActualGraphNativeLogClockCollars Q Idx}(i:I)[CompactSpace (Y i)]
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
    (l:ℝ)(late:U.cut≤l)
    {K:Type*}[TopologicalSpace K](mark:Y i≃ₜK)(P:StationaryFlow (Y i))
    (Pc:Continuous (fun z:ℝ×Y i=>P.eval z.1 z.2))(J₀:ℝ→Y i→M)
    (phys:OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare
      H adm Qe P mark U.time.t J₀)
    (zero:∀s>l,∀y,(N.product (0,U.chart.symm (s,y))).val=J₀ s y):
    letI:=U.charted
    ∃(κ:ℝ)(X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
      (phase:C30RTod5ActualCommonCapAngularPhase X)(a:Y i→OpenPartialHomeomorph (Y i) Ω),
      0≤κ ∧ C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests N Qe i U.chart l κ X phase a ∧
      C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X ∧
      OriginalCurrentlyChosenMixedTravelCapReadsItsOwnActualFourDimensionalRindlerWriter N i U.chart l mark P U.charted κ X phase a ∧
      (∀j,j∈(a j).source) ∧
      (∀j,ContMDiffOn PC PC ∞ (a j) (a j).source) ∧
      ∀j,ContMDiffOn PC PC ∞ (a j).symm (a j).target:=by
  classical
  letI:=U.charted
  letI:IsManifold PC ∞ (Y i):=U.manifold
  letI:Fintype Idx:=Fintype.ofFinite Idx
  obtain ⟨κ,η,G,kp,ep,model,event,flight,flow,A,X,phase,a,F,K₀,d,act,speed,drift,gam,dp,cover,compact,old,shape⟩:=
    c30rTod5_the_actual_mixed_canonical_clock_chooses_one_native_cap_with_its_true_uncut_trajectory_and_the_same_genuine_switch_receiving_angles_and_its_whole_marked_flow
      adm N Qe U l late mark P Pc J₀ phys zero
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×Y i=>P.eval z.1 z.2):=by
    have S:=phase.smooth
    simpa only [act] using S
  have γ:=c30rTod5_the_fixed_actual_mixed_cap_has_its_original_angular_isometry_in_every_real_time_on_its_identical_angular_manifold
    H mark G κ η ep A P ps X a gam
    (fun j=>(shape j).2.1) (fun j=>(shape j).1)
    (fun j=>(shape j).2.2.1) (fun j=>(shape j).2.2.2.1)
    (fun j=>(shape j).2.2.2.2.1) (fun j=>(shape j).2.2.2.2.2.1)
    (fun j y hy=>((shape j).2.2.2.2.2.2 y hy).1) flow
  have yRead(y:Y i):X.Y y=(1:ℝ) • mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0 (1:ℝ):=by
    let D(q:StationaryFlow (Y i)):Ω:=mfderiv RModel PC (fun t:ℝ=>q.eval t y) 0 (1:ℝ)
    have h:X.Y y=phase.ang • D phase.action:=phase.angRead y
    have eq:D phase.action=D P:=congrArg D act
    rw [speed,eq] at h
    exact h
  have wRead(y:Y i):X.W y=0:=by
    simpa only [drift,zero_smul] using phase.driftRead y
  have cd:=c30rTod5_the_actual_one_action_of_a_positive_gravity_cap_also_pays_the_exact_vanishing_second_flux
    X P 1 ps yRead wRead γ
  have price:=the_actual_mixed_cap_read_in_the_already_installed_receiving_angles_has_its_own_intrinsic_screen_equal_to_the_forward_physical_pullback mark A X a (fun i=>(shape i).1) (fun i=>(shape i).2.2.1) (fun i=>(shape i).2.2.2.2.1) (fun i=>(shape i).2.2.2.2.2.1) (fun i y h=>((shape i).2.2.2.2.2.2 y h).1)
  refine ⟨κ,X,phase,a,kp.le,⟨?_,?_⟩,cd,⟨η,G,A,kp,ep,model,event,flow,act,speed,drift,gam,
    fun j=>⟨(shape j).1,(shape j).2.2.1,(shape j).2.2.2.1⟩,price⟩,fun j=>(shape j).2.1,
    fun j=>(shape j).2.2.2.2.1,fun j=>(shape j).2.2.2.2.2.1⟩
  · unfold C30RTod5ActualOldInnerPhysicalTravel
    refine ⟨d,dp,?_⟩
    intro s sl sr y k curve
    have kEq:k=phase.ang:=if_neg kp.ne'
    have ce:curve=(fun t:ℝ=>(N.product (t,U.chart.symm (s,phase.action.eval (-(phase.ang*t)) y))).val):=by
      change (fun t:ℝ=>(N.product (t,U.chart.symm (s,phase.action.eval (-k*t) y))).val)=_
      simp only [kEq,neg_mul]
    change H.g (curve 0) (velocity curve 0) (velocity curve 0)<0
    rw [ce]
    exact old s sl sr y
  intro e θ eqe eqθ
  let U₀ (j:Y i):Set (Y i):=if j∈F then K₀ j else ∅
  have sub(j:Y i):U₀ j⊆(a j).source:=by
    by_cases h:j∈F
    · simpa only [U₀,if_pos h] using (compact j h).2
    · simp only [U₀,if_neg h,empty_subset]
  have all(j:Y i):∃w>0,C30RTod5OnOneRealInnerSwitchTheTimelikeDirectionOfItsActualChosenCap
      N Qe e θ i j κ w X (U₀ j):=by
    by_cases use:j∈F
    · let b:Aw:=⟨some i,j⟩
      have event':∀s>l,∀y,(N.product (0,(e (some i)).symm (s,y))).val=
          G ((Real.exp (-s),Real.exp (-s)),mark y):=by rw [eqe];exact event
      obtain ⟨src,self,get,getInv,forw,back,angular⟩:=shape j
      have eqChart:θ (some i) j=a j:=congrFun eqθ j
      have er:∀y,θ (some i) j y=(A (mark j)).θ (mark y):=by rw [eqChart];exact get
      have ir:∀β∈(A (mark j)).θ.target,(θ (some i) j).symm β=mark.symm ((A (mark j)).θ.symm β):=by
        rw [eqChart];exact fun β _=>getInv β
      have cpt:IsCompact (U₀ j):=by simpa only [U₀,if_pos use] using (compact j use).1
      have ks:U₀ j⊆(θ (some i) j).source:=by rw [eqChart];exact sub j
      have concern:∀y∈U₀ j,mark y∈(A (mark j)).near:=by
        intro y hy
        have H:=sub j hy
        rwa [src] at H
      let f(β:Ω):Ω:=mfderiv PC PC (a j:(Y i)→Ω) ((a j).symm β) (X.Y ((a j).symm β))
      have mov:∀y∈U₀ j,
        let β:=(A (mark j)).θ (mark y)
        let b(t:ℝ×Ω):Ω:=(A (mark j)).θ (mark (P.eval t.1 (mark.symm ((A (mark j)).θ.symm t.2))))
        HasFDerivAt b (fderiv ℝ b (0,β)) (0,β) ∧ fderiv ℝ b (0,β) (1,0)=f β:=by
        intro y hy β b'
        have h:=sub j hy
        have inv:(a j).symm β=y:=by change (a j).symm ((A (mark j)).θ (mark y))=y;rw [←get];exact (a j).left_inv h
        have sh:= (angular y h).2.2.2
        change HasFDerivAt b' (fderiv ℝ b' (0,a j y)) (0,a j y) ∧
          fderiv ℝ b' (0,a j y) (1,0)=mfderiv PC PC (a j:(Y i)→Ω) y (X.Y y) at sh
        rw [get y] at sh
        have fβ:f β=(mfderiv PC PC (a j:(Y i)→Ω) y (X.Y y):Ω):=
          congrArg (fun v:Y i=>(mfderiv PC PC (a j:(Y i)→Ω) v (X.Y v):Ω)) inv
        exact ⟨sh.1,sh.2.trans fβ.symm⟩
      obtain ⟨w,wp,applyTest⟩:=
        c30rTod5_the_fixed_mixed_cap_and_its_native_receiving_angle_pay_the_original_active_physical_switch
          N Qe e θ (⟨some i,j⟩:Aw) mark G κ η l kp ep P Pc flight event' A (mark j) (U₀ j) cpt ks concern
          (fun y hy=>by have q:=(angular y (sub j hy)).2.2.1; rw [get y] at q;exact q)
          (fun y hy=>by have q:=(angular y (sub j hy)).2.1; rw [get y] at q;exact q)
          er ir f mov
      refine ⟨w,wp,?_⟩
      intro c p φ D L B R W S K' δ C ε dom rd installed g gp lp shape' lo hi label tag kap time gap scale fields
        old terminal v x own sw low high
      have values:∀y∈U₀ j,S.Γ b (1,θ (some i) j y)=1 ∧
          S.γ b (1,θ (some i) j y)=c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ (some i) j y) ∧
          S.Y b (1,θ (some i) j y)=f (θ (some i) j y) ∧ S.W b (1,θ (some i) j y)=0:=by
        intro y hy
        have h:=sub j hy
        obtain ⟨G₀,γ₀,Y₀,W₀⟩:=fields y (ks hy)
        simp only [eqChart] at G₀ γ₀ Y₀ W₀ ⊢
        let eθ:OpenPartialHomeomorph (Y i) Ω:=θ (some i) j
        have eid:eθ=a j:=eqChart
        change S.Y b (1,a j y)=mfderiv PC PC (eθ:(Y i)→Ω) y (X.Y y) at Y₀
        change S.W b (1,a j y)=mfderiv PC PC (eθ:(Y i)→Ω) y (X.W y) at W₀
        rw [eid] at Y₀ W₀
        refine ⟨G₀.trans (gam y),γ₀.trans (angular y h).1,?_,?_⟩
        · change S.Y b (1,a j y)=f (a j y)
          have fβ:f (a j y)=(mfderiv PC PC (a j:(Y i)→Ω) y (X.Y y):Ω):=
            congrArg (fun v:Y i=>(mfderiv PC PC (a j:(Y i)→Ω) v (X.Y v):Ω)) ((a j).left_inv h)
          exact Y₀.trans fβ.symm
        · let Dθ:Ω→L[ℝ]Ω:=mfderiv PC PC (a j:(Y i)→Ω) y
          let v:Ω:=mfderiv RModel PC (fun t=>phase.action.eval t y) 0 (1:ℝ)
          have w:(X.W y:Ω)=phase.drift • v:=phase.driftRead y
          have w':Dθ (X.W y)=0:=(congrArg Dθ w).trans ((Dθ.map_smul _ _).trans (by rw [drift];exact zero_smul ℝ _))
          exact W₀.trans w'
      exact applyTest c p φ D L B R W S dom rd installed g gp lp shape' lo hi label
        (by simpa only [kp.ne',if_false] using tag) kap time gap scale values old terminal v x own sw low high
    · refine ⟨1,zero_lt_one,?_⟩
      rw [show U₀ j=∅ from if_neg use]
      exact c30rTod5_empty_receiving_rooms_have_no_physical_switch_events N Qe e θ i j κ 1 X
  choose w wp pay using all
  have dmin(S:Finset (Y i)):∃d>0,∀j∈S,d≤w j:=by
    induction S using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert j S hj ih=>
      obtain ⟨d,dp,h⟩:=ih
      refine ⟨min d (w j),lt_min dp (wp j),?_⟩
      intro k hk;rcases Finset.mem_insert.mp hk with rfl|hk
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h _ hk)
  obtain ⟨w₀,w₀p,lower⟩:=dmin F
  refine ⟨U₀,w₀,w₀p,?_,sub,?_⟩
  · intro y
    obtain ⟨j,jF,yj⟩:=cover y
    exact ⟨j,by simpa only [U₀,if_pos jF] using yj⟩
  · intro j
    by_cases h:j∈F
    · exact c30rTod5_the_same_actual_cap_switch_test_restricts_only_its_true_receiving_angle_and_its_unused_width
        N Qe e θ i j κ w₀ (w j) X (U₀ j) (U₀ j) Subset.rfl (lower j h) (pay j)
    · rw [show U₀ j=∅ from if_neg h]
      exact c30rTod5_empty_receiving_rooms_have_no_physical_switch_events N Qe e θ i j κ w₀ X

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_the_single_mixed_original_end_chooses_its_unaltered_travel_and_cancelled_cap_together_with_the_original_writer_and_actual_tensor_on_its_same_receiving_chart
