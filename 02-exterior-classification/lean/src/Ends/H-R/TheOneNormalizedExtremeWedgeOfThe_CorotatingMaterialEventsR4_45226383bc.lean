import C30RSeatEndsTheSameBareOriginalMarkedExteriorOwnsBothPhysicalEndFieldsAndTheirAllTimeAllOrderLinearRatesInTheExplicitStaticNormalizedExtremeTimeAndItsOneGenuineCorotatingAngularActionR2
import C30RTod5TheSameOriginalExtremeReferenceOwnsItsSmoothCorotatingClockZeroOrbitProductAndTheUniformPhysicalFutureClockOnItsWholeDeepSaturationR3
namespace EMClassification.C30RSeatEnds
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
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
def NativeExtremePhysicalEquationsAndTheirOwnCoRotatingTemporalOrbitChart
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (up:Bool)(ch:ChartedSpace Y ↥c.val)(j:ℝ→ℝ×↥c.val→M):Prop:=
 letI:ChartedSpace Y ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse
 ∃A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A) ∧
 ∃g:↥c.val→ℝ,ContMDiff PC RModel ∞ g ∧ (∀x,0<g x) ∧ ActualOriginalScreenSolenoidalDensity A g ∧
 ∃a₀:ℝ,a₀<0 ∧ (∀ i y,y∈Metric.ball (chartAt Y i i) (A i).d→
   actualNativeHorizonWrittenBalance (A i).A (g ∘ (chartAt Y i).symm) y=a₀) ∧
 let Γ:=fun y=>(-a₀)⁻¹*g y
 ContMDiff PC RModel ∞ Γ ∧ (∀x,0<Γ x) ∧ ActualOriginalScreenSolenoidalDensity A Γ ∧
 (∀ i y,y∈Metric.ball (chartAt Y i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (Γ ∘ (chartAt Y i).symm) y= -1) ∧
 (∀s x,Γ (D.P.eval s x)=Γ x) ∧ OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ ∧
 ∃(W:(y:↥c.val)→TangentSpace PC y)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y)) ∧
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
 (∀s t x,P s (Q t x)=Q t (P s x)) ∧ ((∀s x,P s x=x ∧ Q s x=x) ∨ ∃(Ω k:ℝ)(Z:ℝ→↥c.val→↥c.val),
     (0<Ω ∨ 0<k) ∧ (∀s t x,Z (s+t) x=Z s (Z t x)) ∧ (∀x,Z 0 x=x) ∧
     ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>Z z.1 z.2) ∧
     (∀t x u v,γ (Z t x) (mfderiv PC PC (Z t) x u) (mfderiv PC PC (Z t) x v)=γ x u v) ∧
     (∀t,(∀x,Z t x=x)↔∃n:ℤ,t=(n:ℝ)*(2*Real.pi)) ∧
     (∀t x,P t x=Z (Ω*t) x ∧ Q t x=Z (k*t) x) ∧
     ∀x,(mfderiv RModel PC (fun t=>P t x) 0 (1:ℝ) : Y)=Ω • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Y) ∧
       (mfderiv RModel PC (fun t=>Q t x) 0 (1:ℝ) : Y)=k • (mfderiv RModel PC (fun t=>Z t x) 0 (1:ℝ) : Y))) ∧
 (let G:=fun (x t:ℝ)(θ:↥c.val)=>let y:=Φ (θ,-Real.log x);j (Γ y*x) (t-1/x,y)
 ∃δ>0,∀x∈Ioo (0:ℝ) δ,∀t θ,G x t θ∈H.outside ∧
 (∀s,G x (t+s) (D.P.eval s θ)=H.flow.eval (orientedStationaryTime up s) (G x t θ)) ∧
 (∀s,G x (t+orientedStationaryTime up s) (D.P.eval (orientedStationaryTime up s) θ)=H.flow.eval s (G x t θ)) ∧
 velocity (fun s:ℝ=>G x (t+s) (D.P.eval s θ)) 0=Q.T (G x t θ)) ∧
 (∀(i:↥c.val)(z:SpaceTimeModel),0<axisRead 1 z→chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d→
 ∀a b:Ix4,actualCorotatingLimitingMetric A Γ W Φ i z a b=
 actualNHDegenerateStaticTimeModel (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (chargedGaussianAngleProjection z)))
  (Γ ((chartAt Y i).symm (chargedGaussianAngleProjection z))) (axisRead 1 z)
  (chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chargedGaussianAngleProjection z)) (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b))) ∧
 (∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢ(chartAt Y i).target→
 let S:={w:E|(axisRead 1 w,chargedGaussianAngleProjection w)∈K}
 ∀em:Bool,let b:=if em then H.F else H.g
  let h:=if em then actualCorotatingLimitingFaraday A Γ Φ i else actualCorotatingLimitingMetric A Γ W Φ i
  let g:=fun ε:ℝ=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent j i Γ Φ ε) b
  ∃η>0,∀a b:Ix4,∀I:List Ix4,∃C₀≥0,∀ε∈Ioo (0:ℝ) η,∀w∈S,
    |gncActualOrdinaryWord I (fun q=>g ε q a b-h q a b) w|≤C₀*ε) ∧
 let Q:=OrbitSpace H.flow H.outside
 letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 ∀θ:ℝ,∀adm:RestActualOriginalPhysicalEndReceipt H θ,
 let K:=RModel.prod PC
    ∃ (τ ρ:M→ℝ)(w B l:ℝ)(k:OpenPartialHomeomorph Q (ℝ×↥c.val)),
      0<w ∧ 0≤B ∧ k.target=Ioi l×ˢ(univ:Set ↥c.val) ∧ k.source⊆e.source ∧
      ContMDiffOn CutModel K ∞ k k.source ∧ ContMDiffOn K CutModel ∞ k.symm k.target ∧
      (∀p∈H.outside,∀s,τ (H.flow.eval s p)=s+τ p ∧ ρ (H.flow.eval s p)=ρ p) ∧
      (∀r∈Ioo (0:ℝ) w,∀s y,ρ (j r (s,y))=r/Γ y ∧ τ (j r (s,y))=orientedStationaryTime up (s+Γ y/r)) ∧
      (∀b>l,∀y:↥c.val,
        let p:=j (Γ y*Real.exp (-b)) (-Real.exp b,Φ (y,b))
        ∃h:p∈H.outside,k.symm (b,y)=H.actualOrbitProjection ⟨p,h⟩ ∧ τ p=0 ∧ ρ p=Real.exp (-b)) ∧
      (∀s>l,IsClosed (k.symm '' (Ici s×ˢ(univ:Set ↥c.val))) ∧ IsOpen (k.symm '' (Ioi s×ˢ(univ:Set ↥c.val))) ∧
        e.symm '' (Ioi (s+B)×ˢ(univ:Set ↥c.val))⊆k.symm '' (Ioi s×ˢ(univ:Set ↥c.val)) ∧
        k.symm '' (Ioi s×ˢ(univ:Set ↥c.val))⊆e.symm '' (Ioi (s-B)×ˢ(univ:Set ↥c.val))) ∧
      ∃ a≥l,
        let U:={q | q∈k.source ∧ a<(k q).1}
        ∃ clock:C30RTod5ActualDeepEndClock adm U (fun q=>(k q).1),
          clock.t=τ ∧ clock.ell=(fun m=> -Real.log (ρ m))


theorem the_genuine_zero_gravity_reference_and_its_actual_registered_initial_cut_have_their_explicit_static_model_both_all_order_fields_and_the_same_full_future_time_and_orbit_coordinates
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)
 (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(Tp:0<T)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (info:ActualCompleteChargedExtremeEndOnThisCountedMaterialReference R P c D)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))(t:ℝ)(tp:0<t)(ta:t<D.a)
 (et:e.target=Ioi (-Real.log t)×ˢ(univ:Set ↥c.val))
 (ec:∀a,-Real.log t<a→IsClosed {q|q∈e.source∧a≤(e q).1})
 (er:∀a,-Real.log t<a→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-a)∧e.symm (a,y)=D.b (r,y)):
 letI :ChartedSpace Y ↥c.val:=ch
 let Q:=if up then H else H.horizonTimeReverse;let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃hit:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),hit⟩)→
 (∃δ>0,∀r∈Ioo (-δ) δ,∀y:↥c.val,let L:=fun w:ℝ×(ℝ×↥c.val)=>J w.1 w.2
   ∃U:OpenPartialHomeomorph (ℝ×(ℝ×↥c.val)) M,(r,0,y)∈U.source∧ EqOn L U U.source ∧
   ∀z∈U.source,ContMDiffAt (RModel.prod (RModel.prod PC)) STModel ∞ L z∧ContMDiffAt STModel (RModel.prod (RModel.prod PC)) ∞ U.symm (L z))→
 NativeExtremePhysicalEquationsAndTheirOwnCoRotatingTemporalOrbitChart R c D e up ch J:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J base rooms
 obtain ⟨A,owns,g,sg,pg,pdeg,a,neg,bal,gs,gp,pde,tuned,invariant,rad,W,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,explicit,rates⟩:=info up T Tp ch u V N model
 let Γ:=fun y=>(-a)⁻¹*g y
 refine ⟨A,owns,g,sg,pg,pdeg,a,neg,bal,gs,gp,pde,tuned,invariant,rad,W,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,explicit,rates,?_⟩
 dsimp only
 intro θ adm
 let L:SpaceTimeModel≃L[ℝ]C30RTod5GaussianChartModel:=ContinuousLinearEquiv.ofFinrankEq (by simp [SpaceTimeModel,C30RTod5GaussianChartModel,Module.finrank_prod])
 obtain ⟨δ,dp,normal⟩:=rooms
 have closed(a:ℝ)(h:-Real.log t<a):IsClosed (e.symm '' (Ici a×ˢ(univ:Set ↥c.val))):=by
  convert ec a h using 1
  ext q
  constructor
  · rintro ⟨p,ps,rfl⟩
    have pt:p∈e.target:=by rw [et];exact ⟨h.trans_le ps.1,mem_univ _⟩
    exact ⟨e.map_target pt,by rw [e.right_inv pt];exact ps.1⟩
  · rintro ⟨qs,deep⟩
    exact ⟨e q,⟨deep,mem_univ _⟩,e.left_inv qs⟩
 have smooth:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>Φ (z.2,z.1)):=sm.comp (contMDiff_snd.prodMk contMDiff_fst)
 exact c30rTod5_the_fixed_original_degenerate_end_produces_its_actual_saturated_sharp_temporal_clock_and_the_same_normalized_clock_zero_filling_coordinates
  adm R c up T Tp D ch u V N model L A Γ gs gp rad owns tuned (fun s y=>Φ (y,s)) smooth init (fun s t y=>by rw [add_comm];exact grp y t s) (fun t x=>inv t x) invariant base e t tp ta et closed er δ dp
    (fun r hr y=>normal r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ y)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_zero_gravity_reference_and_its_actual_registered_initial_cut_have_their_explicit_static_model_both_all_order_fields_and_the_same_full_future_time_and_orbit_coordinates
