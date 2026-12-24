import C30RTod5TheOriginalExtremeGaussianAndItsFixedCapPayAllTheGenuineInputsInEveryOneOfTheirActualSwitchReceivingRooms

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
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
/-- Extract once the charged Gaussian, its density and both
physical angle actions from the actual terminal-clock packet.
They give the whole old trajectory and the actual model/field
data for every open receiving room of its active signed cutoff,
on the same chosen angular cap. -/
theorem c30rTod5_the_same_actual_extreme_clock_and_zero_cut_supply_one_selected_cap_and_all_its_old_and_active_switch_physical_input
    (N₀:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    (c:edgeComponents R.sectionSet)[PreconnectedSpace ↥c.val][T2Space ↥c.val][CompactSpace ↥c.val]
    [Nonempty ↥c.val][SecondCountableTopology ↥c.val][MeasurableSpace ↥c.val][BorelSpace ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(tp:0<T)
    (period:∃a>0,∀y∈c.val,F a y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(l:ℝ):
    letI:=ch
    let J:=fun (r:ℝ)(y:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V y,r • N y)
    let σ:=orientedStationaryTime up 1

    ∀(time:M→ℝ)(write:ℝ→↥c.val→M),
      OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut
        R c D up ch J time write →
      (∀ s>l,∀y,(N₀.product (0,e.symm (s,y))).val=write s y) →
    ∃ (A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H J i)
      (Γ:↥c.val→ℝ)(W:(y:↥c.val)→TangentSpace PC y)(Φ:↥c.val×ℝ→↥c.val)
      (X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥c.val)
      (P:C30RTod5ActualCommonCapAngularPhase X),
      let E₀(r t:ℝ)(y:↥c.val):M:=let a:=Φ (y,-Real.log r);J (Γ a*r) (t-1/r,a)
      X.Γ=Γ ∧ X.γ=actualOriginalChargedTangentGramCLM A ∧
      (∀y,X.Y y=σ • mfderiv RModel PC (fun t=>D.P.eval t y) 0 (1:ℝ)) ∧ (∀y,X.W y=σ • W y) ∧
      ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2) ∧
      (∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=E₀ (Real.exp (-s)) 0 y) ∧
      (∃η>0,∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (D.P.eval (σ*t) y)) ∧
      (∀i ε t r z,originalChargedScaledCorotatingEvent J i Γ Φ ε (c30rTod5CanonicalTravelSlots.symm (t,r,z))=
        E₀ (ε*r) (t/ε) ((chartAt Ω i).symm z)) ∧
      (∃w>0,∀s>l,Real.exp (-s)<w→∀y,
        let r:=Real.exp (-s)
        let curve (t:ℝ):M:=(N₀.product (t,e.symm (s,P.action.eval (-(P.ang+r*P.drift)*t) y))).val
        H.g (curve 0) (velocity curve 0) (velocity curve 0)<0) ∧
      (    ∀(i:↥c.val)(B:Set Ω),IsCompact B→B.Nonempty→B⊆ball ((chartAt Ω i) i) (A i).d →
      let e:=chartAt Ω i
      let g:=Γ∘e.symm
      let γ:=fun y:Ω=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
      let W₀:=chargedNativePhysicalDriftVector (A i).A g
      let J₀:=originalChargedScaledCorotatingEvent J i Γ Φ
      let f (y:Ω):Ω:=mfderiv PC PC e (e.symm y) (X.Y (e.symm y))
      let move(t:ℝ×Ω):Ω:=e (D.P.eval (σ*t.1) (e.symm t.2))
      (B⊆e.target) ∧ ContinuousOn g B ∧ ContinuousOn γ B ∧ (∀y∈B,0<g y) ∧
      (∀y∈B,∀u v,γ y u v=γ y v u) ∧ (∀y∈B,∀u,u≠0→0<γ y u u) ∧
      (∀y∈B,X.Γ (e.symm y)=g y ∧ c30rTod5LiteralAngularGramWrittenIn X.γ e y=γ y ∧
        (mfderiv PC PC e (e.symm y) (X.W (e.symm y)):Ω)=σ • W₀ y ∧
        HasFDerivAt move (fderiv ℝ move (0,y)) (0,y) ∧ fderiv ℝ move (0,y) (1,0)=f y) ∧
      ∃η>0,∃D₀>0,
        (∀r∈Ioo (0:ℝ) η,∀s:ℝ,s^2=1→∀t:ℝ,∀y∈B,
          let z:=c30rTod5CanonicalTravelSlots.symm (t,1,y)
          let raw:=restMassActualNativeSpacetimeTensorPull (J₀ r) H.g
          let frame:=c30rTod5OriginalExtremeCoframeLeg s (W₀ y)
          dist (fun a b:Ix4=>chartB raw z (frame (eAxis a)) (frame (eAxis b)))
            (c30rTod5NormalizedOriginalExtremeCapFourMatrix (g y) (γ y))≤D₀*r) ∧
        (∀r∈Ioo (0:ℝ) η,∀y∈B,MDifferentiableAt STModel STModel (J₀ r)
          (c30rTod5CanonicalTravelSlots.symm (0,1,y)))):=by
  classical
  letI:=ch
  letI:IsManifold PC ∞ ↥c.val:=model.2.1
  intro J σ time write physical zeroRead
  obtain ⟨A,owns,g,gsm,gp,ge,a₀,an,balance,gs,pos,pde,normalized,invP,rm,
    W,Φ,drift,flow,zero,ic,add,inv,gram,per,actual,commun,flight,lim,jets,timeRead,writeRead⟩:=physical
  let Γ:↥c.val→ℝ:=fun y=>(-a₀)⁻¹*g y
  let E₀(r t:ℝ)(y:↥c.val):M:=let a:=Φ (y,-Real.log r);J (Γ a*r) (t-1/r,a)
  have event(s:ℝ)(hs:s>l)(y:↥c.val):(N₀.product (0,e.symm (s,y))).val=
      J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)):=(zeroRead s hs y).trans (writeRead s y)
  have rr:∀s:ℝ,orientedStationaryTime up s=σ*s:=by intro t;cases up <;> simp [σ,orientedStationaryTime]
  have motion:∃η>0,∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (E₀ r 0 y)=E₀ r (σ*t) (D.P.eval (σ*t) y):=by
    obtain ⟨η,ηp,this⟩:=flight
    refine ⟨η,ηp,?_⟩
    intro r hr t y
    have h:=((this r hr 0 y).2.2.1 t).symm
    simpa only [E₀,zero_add,rr] using h
  have z:∀s>l,∀y,(N₀.product (0,e.symm (s,y))).val=E₀ (Real.exp (-s)) 0 y:=by
    intro s hs y
    rw [event s hs]
    change J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))=
      J (Γ (Φ (y,-Real.log (Real.exp (-s))))*Real.exp (-s))
        (0-1/Real.exp (-s),Φ (y,-Real.log (Real.exp (-s))))
    have r:1/Real.exp (-s)=Real.exp s:=by rw [Real.exp_neg,one_div,inv_inv]
    have gi:Γ (Φ (y,s))=Γ y:=inv s y
    rw [Real.log_exp,neg_neg,gi,r,zero_sub]
  obtain ⟨X,P,xΓ,xγ,xY,xW,cancel,old⟩:=
    c30rTod5_the_original_extreme_cylinder_with_its_same_fixed_cap_and_both_physical_drifts_pays_its_literal_old_travel_direction_at_every_deep_angle
      N₀ R c D up T tp period ch u V N model e l A owns Γ gs pos pde rm W Φ drift flow zero ic add inv gram per actual commun event motion
  have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,pS,_,_,_,_,_⟩:=model
    exact pS
  refine ⟨A,Γ,W,Φ,X,P,xΓ,xγ,xY,xW,ps,z,motion,?_,old,?_⟩
  · intro i ε t r z
    have read:originalLinearPhaseReading (c30rTod5CanonicalTravelSlots.symm (t,r,z))=(t,r,z):=rfl
    unfold originalChargedScaledCorotatingEvent
    rw [read]
  · exact c30rTod5_every_actual_extreme_switch_receiving_room_reads_its_same_fixed_material_cap_and_full_original_compensated_tensor_before_the_cut
      R c D up T tp period ch u V N model A owns Γ gs pos pde rm W Φ drift flow zero ic add inv gram per actual X xΓ xγ xY xW

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_extreme_clock_and_zero_cut_supply_one_selected_cap_and_all_its_old_and_active_switch_physical_input
