import C30RSeatEndsTheOriginalExtremeBlackHoleEndHasItsLiteralRankOneDeformedMetricModelAndUniformErrorsInEveryNativeCorotatingJetOnAllTimesAndTheWholePhysicalErnstParameterIntervalR5
import C30RTod5TheBareOriginalExteriorAndAllItsActualPhysicalFillsUseOneLiteralCanonicalErnstGaugeAndOriginalADMHarmonicClock
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω₀" => (ℝ×ℝ)
def OriginalActualTerminalZeroCutRetainsItsSameNormalizedChargedFieldsAndItsWholeSharpMetricFamilyOnThatIdenticalExtremeEnd
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)(R:OriginalC30RSignedDegreeSection H)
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
 (∀s y,zeroCut s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))) ∧
 ∃horizon:↥c.val→V₃,ContMDiff PC 𝓘(ℝ,V₃) ∞ horizon ∧ (∀s y,horizon (D.P.eval s y)=horizon y) ∧
 (∀s y,horizon (Φ (y,s))=horizon y) ∧
 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 ∃δ>0,∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
 |gncActualOrdinaryWord I (fun q=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) q a b) z-
   gncActualOrdinaryWord I (fun q=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s q a b) z|≤L*ε

def OriginalTrueFourTerminalRimsOfThisPhysicalClockWithTheWholeSharpDeformationOfTheVerySameDegenerateModel
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)(R:OriginalC30RSignedDegreeSection H)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (time:M→ℝ)(zeroCut:ℝ→↥c.val→M):Prop:=
 (∃(up:Bool)(_ :∀p∈c.val,p.val.point∈if up then H.Hplus else H.Hminus)
   (T:ℝ)(_ :0<T)(_ :∀p∈c.val,P T p=p)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)(κ:ℝ)
   (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z)),
   let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
   ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N κ ∧
   (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩) ∧
   ((κ=0 ∧ OriginalActualTerminalZeroCutRetainsItsSameNormalizedChargedFieldsAndItsWholeSharpMetricFamilyOnThatIdenticalExtremeEnd Qe R c D up ch J time zeroCut) ∨
    (0<κ ∧ OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R c e up κ T ch J time zeroCut))) ∨
 ((¬∃up:Bool,∀p∈c.val,p.val.point∈if up then H.Hplus else H.Hminus) ∧
  ∃(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
   OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧
   ((∃contained:c.val⊆U,let φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface:=fun y=>b ⟨y.val,contained y.property⟩
      IsOpenEmbedding φ ∧ OriginalAttainedMarkedPhysicalCountingSource R c φ B D ∧
      OriginalNormalizedMixedTerminalRindlerFieldsForThisVeryClockAndItsActualClockZeroCut H D.P (fun y:↥c.val=>(⟨φ y,mem_range_self y⟩:Set.range φ)) time zeroCut) ∨
    ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧
      OriginalNormalizedMixedTerminalRindlerFieldsForThisVeryClockAndItsActualClockZeroCut H D.P (id:↥c.val→↥c.val) time zeroCut)))

theorem the_actual_same_fixed_four_terminal_clocks_and_their_zero_events_keep_the_complete_sharp_family_on_every_genuine_extreme_model
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R c)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (time:M→ℝ)(zeroCut:ℝ→↥c.val→M)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
 (fields:OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P c D e time zeroCut):
 OriginalTrueFourTerminalRimsOfThisPhysicalClockWithTheWholeSharpDeformationOfTheVerySameDegenerateModel Qe R P c D e time zeroCut:=by
 classical
 rcases fields with ord|mixed
 · left
   obtain ⟨up,tag,T,tp,period,ch,κ,u,V,N,model,ref,orig⟩:=ord
   refine ⟨up,tag,T,tp,period,ch,κ,u,V,N,model,ref,?_⟩
   rcases orig with ⟨zero,exactFields⟩|positive
   · subst κ
     refine Or.inl ⟨rfl,?_⟩
     letI:ChartedSpace (ℝ×ℝ) ↥c.val:=ch
     letI:IsManifold PC ∞ ↥c.val:=model.2.1
     let Q:=if up then H else H.horizonTimeReverse
     let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
     obtain ⟨A,owns,g,sg,pg,eg,A₀,neg,bal,gs,gp,pde,tuned,station,rad,W,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,lim,rates,clock,cut⟩:=exactFields
     let Γ:=fun y=>(-A₀)⁻¹*g y
     have sharp:=the_genuine_extreme_end_of_the_original_metric_after_the_whole_Ernst_deformation_has_the_predicted_same_scaled_normal_form_and_sharp_angular_screen_with_uniform_all_order_errors_at_all_times adm Qe aeq beq teq R c up ⟨T,tp,period⟩ T tp D ch u V N model cycles A owns Γ gs gp pde rad W Φ wr sm init ic grp inv iso per station motions.2.1 static
     exact ⟨A,owns,g,sg,pg,eg,A₀,neg,bal,gs,gp,pde,tuned,station,rad,W,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,lim,rates,clock,cut,sharp⟩
   · exact Or.inr positive
 · exact Or.inr mixed
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_same_fixed_four_terminal_clocks_and_their_zero_events_keep_the_complete_sharp_family_on_every_genuine_extreme_model
