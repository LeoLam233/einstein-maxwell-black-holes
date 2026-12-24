import C30RTod5ACofinalNativePhysicalClockAndItsOwnLateChartGiveTheExactInnerRimPacketWithNoClockChoiceR2
import C30RSeatEndsTheOneNormalizedExtremeWedgeOfTheOriginalCountedEndRosterHasItsActualEndClockAndOpenRadiusTogetherWithAllSpacetimeJetsOfBothFieldsOnExactlyTheSameCorotatingMaterialEventsR4
namespace EMClassification.Tod4
open C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "E" => SpaceTimeModel
local notation "Ω₀" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω₀)
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
def OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (up:Bool)(ch:ChartedSpace Ω₀ ↥c.val)(j:ℝ→ℝ×↥c.val→M)(time:M→ℝ)(zeroCut:ℝ→↥c.val→M):Prop:=
 letI:ChartedSpace Ω₀ ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 ∃A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A) ∧
 ∃g:↥c.val→ℝ,ContMDiff PC RModel ∞ g ∧ (∀x,0<g x) ∧ ActualOriginalScreenSolenoidalDensity A g ∧
 ∃a₀:ℝ,a₀<0 ∧ (∀ i y,y∈Metric.ball (chartAt Ω₀ i i) (A i).d→
   actualNativeHorizonWrittenBalance (A i).A (g ∘ (chartAt Ω₀ i).symm) y=a₀) ∧
 let Γ:=fun y=>(-a₀)⁻¹*g y
 ContMDiff PC RModel ∞ Γ ∧ (∀x,0<Γ x) ∧ ActualOriginalScreenSolenoidalDensity A Γ ∧
 (∀ i y,y∈Metric.ball (chartAt Ω₀ i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (Γ ∘ (chartAt Ω₀ i).symm) y= -1) ∧
 (∀s x,Γ (D.P.eval s x)=Γ x) ∧ OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ ∧
 ∃(W:(y:↥c.val)→TangentSpace PC y)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Ω₀ i).source→chartAt Ω₀ i y∈Metric.ball (chartAt Ω₀ i i) (A i).d→
 mfderiv PC PC (chartAt Ω₀ i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω₀ i).symm) (chartAt Ω₀ i y)) ∧
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ ∧ (∀x,Φ (x,0)=x) ∧
 (∀x,IsMIntegralCurve (fun s=>Φ (x,s)) W) ∧ (∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) ∧
 (∀s x,Γ (Φ (x,s))=Γ x) ∧
 (∀s x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x u) (mfderiv PC PC (fun z=>Φ (z,s)) x v)=actualOriginalChargedTangentGram A x u v) ∧
 (∃T>0,∀y,Φ (y,T)=y) ∧ OriginalActualCorotatingChargedGaussianMetric A Γ Φ ∧
 (let P:=D.P.eval
 let Q:=fun (s:ℝ)(x:↥c.val)=>Φ (x,s)
 let γ:=actualOriginalChargedTangentGramCLM A
 (∀s x,mfderiv PC PC (P s) x (W x)=W (P s x)) ∧
 (∀s t x,P s (Q t x)=Q t (P s x)) ∧ ((∀s x,P s x=x ∧ Q s x=x) ∨ ∃(speed k:ℝ)(Z:ℝ→↥c.val→↥c.val),
     (0<speed ∨ 0<k) ∧ (∀s t x,Z (s+t) x=Z s (Z t x)) ∧ (∀x,Z 0 x=x) ∧
     ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>Z z.1 z.2) ∧
     (∀t x u v,γ (Z t x) (mfderiv PC PC (Z t) x u) (mfderiv PC PC (Z t) x v)=γ x u v) ∧
     (∀t,(∀x,Z t x=x)↔∃n:ℤ,t=(n:ℝ)*(2*Real.pi)) ∧
     (∀t x,P t x=Z (speed*t) x ∧ Q t x=Z (k*t) x) ∧
     ∀x,(mfderiv RModel PC (fun t=>P t x) 0 (1:ℝ) : Ω₀)=speed • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Ω₀) ∧
       (mfderiv RModel PC (fun t=>Q t x) 0 (1:ℝ) : Ω₀)=k • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Ω₀))) ∧
 (let G:=fun (x t:ℝ)(θ:↥c.val)=>let y:=Φ (θ,-Real.log x);j (Γ y*x) (t-1/x,y)
 ∃δ>0,∀x∈Ioo (0:ℝ) δ,∀t θ,G x t θ∈H.outside ∧
 (∀s,G x (t+s) (D.P.eval s θ)=H.flow.eval (orientedStationaryTime up s) (G x t θ)) ∧
 (∀s,G x (t+orientedStationaryTime up s) (D.P.eval (orientedStationaryTime up s) θ)=H.flow.eval s (G x t θ)) ∧
 velocity (fun s:ℝ=>G x (t+s) (D.P.eval s θ)) 0=Q.T (G x t θ)) ∧
 (∀(i:↥c.val)(z:SpaceTimeModel),0<axisRead 1 z→chargedGaussianAngleProjection z∈Metric.ball (chartAt Ω₀ i i) (A i).d→
 ∀a b:Ix4,actualCorotatingLimitingMetric A Γ W Φ i z a b=
 actualNHDegenerateStaticTimeModel (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (chargedGaussianAngleProjection z)))
  (Γ ((chartAt Ω₀ i).symm (chargedGaussianAngleProjection z))) (axisRead 1 z)
  (chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω₀ i).symm) (chargedGaussianAngleProjection z)) (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b))) ∧
 (∀(i:↥c.val)(K:Set (ℝ×Ω₀)),IsCompact K→K⊆Ioi (0:ℝ)×ˢ(chartAt Ω₀ i).target→
 let S:={w:E|(axisRead 1 w,chargedGaussianAngleProjection w)∈K}
 ∀em:Bool,let b:=if em then H.F else H.g
  let h:=if em then actualCorotatingLimitingFaraday A Γ Φ i else actualCorotatingLimitingMetric A Γ W Φ i
  let g:=fun ε:ℝ=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j i Γ Φ ε) b
  ∃η>0,∀a b:Ix4,∀I:List Ix4,∃C₀≥0,∀ε∈Ioo (0:ℝ) η,∀w∈S,
    |gncActualOrdinaryWord I (fun q=>g ε q a b-h q a b) w|≤C₀*ε) ∧
 (∃w>0,∀r∈Ioo (0:ℝ) w,∀s y,time (j r (s,y))=orientedStationaryTime up (s+Γ y/r)) ∧
 ∀s y,zeroCut s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))

theorem the_one_stationary_extreme_terminal_packet_retains_its_same_positive_solenoidal_density_corotating_material_family_and_the_all_order_fields_for_its_actual_glued_time_and_zero_section
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (ch:ChartedSpace Ω ↥c.val)
    (j:ℝ→ℝ×↥c.val→M)
    (info:NativeExtremePhysicalEquationsAndTheirOwnCoRotatingTemporalOrbitChart R c D e up ch j)
    (man:letI:ChartedSpace Ω ↥c.val:=ch;IsManifold I₂ ∞ ↥c.val)
    {Idx:Type*}(C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) Idx)(i:Idx)
    (source:(C.room i:Set (OrbitSpace H.flow H.outside))=e.source)
    (depth:C.depth i=fun q=>(e q).1) :
    ∃ U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) C i,
      U.charted=ch ∧ ∃ cut:ℝ→↥c.val→M,
        OriginalDegenerateChargedFieldsOfThisVeryNormalizedTerminalClockAndItsActualCorotatingZeroCut R c D up ch j U.time.t cut ∧
        ∀s>U.cut,∀y:↥c.val,∃h:cut s y∈H.outside,U.chart.symm (s,y)=H.actualOrbitProjection ⟨cut s y,h⟩ ∧ U.time.t (cut s y)=0 := by
  classical
  letI:ChartedSpace Ω ↥c.val:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=man
  obtain ⟨A,owns,g,gs,gp,pde,a₀,an,balance,Γs,Γp,Γpde,one,ginv,model,
    W,Φ,drift,flow,zero,integral,add,inv,gram,period,actual,commun,flight,explicit,jets,final⟩:=info
  obtain ⟨t,ρ,w,B,l,k,wp,BN,kt,ks,kf,kb,affine,read,event,late,a,al,clock,ct,cl⟩:=final τ adm
  obtain ⟨U,chU,ke,hl,cut,time⟩:=
    c30rTod5_an_actual_inner_clock_and_its_cofinal_physical_smooth_product_make_one_late_packet_on_the_same_label
      adm C i e k source depth ks l a kt clock ⟨kf,kb⟩ (fun b h=>(late b h).1)
      (fun b h=>⟨b+B,(late b h).2.2.1⟩)
  let Γ:↥c.val→ℝ:=fun y=>(-a₀)⁻¹*g y
  let Z:ℝ→↥c.val→M:=fun s y=>j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))
  have clockIdentity:U.time.t=t:=time.trans ct
  refine ⟨U,chU,Z,?_,?_⟩
  · refine ⟨A,owns,g,gs,gp,pde,a₀,an,balance,Γs,Γp,Γpde,one,ginv,model,
      W,Φ,drift,flow,zero,integral,add,inv,gram,period,actual,commun,flight,explicit,jets,⟨w,wp,?_⟩,fun _ _=>rfl⟩
    intro r rr s y
    rw [clockIdentity]
    exact (read r rr s y).2
  · intro s hs y
    obtain ⟨hp,hq,h0,_⟩:=event s ((al.trans cut).trans_lt hs) y
    exact ⟨hp,ke.symm ▸ hq,by rw [clockIdentity];exact h0⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_one_stationary_extreme_terminal_packet_retains_its_same_positive_solenoidal_density_corotating_material_family_and_the_all_order_fields_for_its_actual_glued_time_and_zero_section
