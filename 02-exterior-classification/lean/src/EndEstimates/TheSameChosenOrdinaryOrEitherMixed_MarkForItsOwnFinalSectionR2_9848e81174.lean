import C30RTod6EachActualRegisteredPositiveCapAlreadyOwnsItsCompleteFixedComparisonSphereProofOnExactlyTheNativeRotationClockAndItsGenuineUncutRimAtlas
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S][TopologicalSpace C]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
/-- All incoming data of the true signed late-root sector pertain to just
this physical spacetime chart. The open-foot comparison and material time
are paid before any final root and before any observed norm of its height. -/
def C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd
 (Qe:ActualNormalizedErnstPotentials H)(N:RestActualOriginalPhysicalEndReceipt H τ)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(k:OpenPartialHomeomorph C Ω)(act:StationaryFlow C)
 (X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(W:Opens E)(κ μ ν σ l:ℝ)(y:Ω):Prop:=
 (∃angular:ℝ×Ω→Ω, c30rTod6TheTruePhysicalEndHasAllFixedSectorInputsOnItsOwnFoot Qe X g g₁ W y κ σ angular) ∧
 (∀B:ℝ,0≤B→c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Qe X g W κ μ ν B y) ∧
 ∀lo≥l,∀U:Opens E,c30rTod5LiftArmScreen y∈U→c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e k act X U μ ν κ σ lo y

theorem the_same_physical_ordinary_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range
 (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (gap:∀q:C30RBase H,c30rOriginalF H (adm.product (0,q)).val<1)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let K:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>K.actualExpBase (V w,r • N w)
 let P:=fun z:ℝ×↥c.val=>D.P.eval z.1 z.2
 ∀(e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥c.val))(lo:ℝ),
   (∀v>lo,∀w,(adm.product (0,e.symm (v,w))).val=J ((κ/2)*Real.exp (-v)^2) (-((2*v-Real.log (κ/2))/(2*κ)),w))→
 ∀i:↥c.val,∃(A:ActualNativeGaussianFermiWriter H J κ T i)(W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A),
 C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe adm e (chartAt Ω i) D.P (actualArmSpacetimeRead J κ i) W.g A.G W.O κ (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ (if up then 1 else -1) lo ((chartAt Ω i) i):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro K J P e lo event i
 let σ:ℝ:=if up then 1 else -1
 have ss:σ^2=1:=by cases up <;> norm_num [σ]
 have mp:0<Real.sqrt (κ/2):=Real.sqrt_pos.mpr (half_pos kp)
 obtain ⟨η,ep,move⟩:=model.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
 have flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c.val,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,D.P.eval (σ*t) v.2):=by
   intro r hr v t
   have hR:r∈Ioo (-η) η:=⟨(neg_lt_zero.mpr ep).trans hr.1,hr.2⟩
   have ident:orientedStationaryTime up (σ*t)=t:=by cases up <;>simp [σ,orientedStationaryTime]
   exact (congrArg (fun t₁=>H.flow.eval t₁ (J r v)) ident.symm).trans (((move r hR v).2.1 (σ*t)).symm)
 obtain ⟨A,W,base,observer⟩:=c30rTod6_each_true_positive_ordinary_end_has_its_own_whole_parameter_sector_and_central_physical_observer_on_the_same_actual_receiver_in_either_original_time_orientation adm Qe qa qb qψ gap R c up T tp D ch u V N κ kp model i
 have here:(chartAt Ω i) i∈(chartAt Ω i).target:=(chartAt Ω i).map_source (mem_chart_source Ω i)
 refine ⟨A,W,⟨_,base⟩,fun B bp=>observer _ _ _ mp (inv_pos.mpr mp) bp,?_⟩
 intro lo' lower raw yRaw
 exact c30rTod6_the_same_ordinary_unit_clock_of_the_fixed_roster_supplies_the_entire_punctured_support_reader_for_each_of_its_actual_late_filling_annuli adm e J D.P κ σ lo' η kp ep ss flight (fun r hr=>event r (lower.trans_lt hr)) i _ here raw yRaw

theorem the_same_physical_mixed_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range
 {D:Type*}[TopologicalSpace D](adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (gap:∀q:C30RBase H,c30rOriginalF H (adm.product (0,q)).val<1)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(act:StationaryFlow C)
 (κ T η lo:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)
 (ac:Continuous (fun p:ℝ×C=>act.eval p.1 p.2))(per:∀y,act.eval T y=y)
 (action:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀w,
  J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),mark (act.eval s w))=H.flow.eval s (J (p,mark w)))
 (event:∀s>lo,∀y,(adm.product (0,e.symm (s,y))).val=J ((Real.exp (-s),Real.exp (-s)),mark y))
 (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (atI:i∈A.near):
 C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe adm e (mark.toOpenPartialHomeomorph.trans A.θ) act A.X W.g A.g W.O κ 1 1 1 lo (A.θ i):=by
 classical
 let F:=fun p:ℝ×D=>mark (act.eval p.1 (mark.symm p.2))
 have fc:Continuous F:=mark.continuous.comp (ac.comp (continuous_fst.prodMk (mark.symm.continuous.comp continuous_snd)))
 have id₀(x:D):F (0,x)=x:=by simp [F,act.zero]
 have pe(x:D):F (T,x)=x:=by simp [F,per]
 have mv:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀v,
  J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,v))=H.flow.eval s (J (p,v)):=by
   intro p hp s hs v
   simpa only [F,mark.apply_symm_apply] using action p hp s hs (mark.symm v)
 have fl:∀r∈Ioo (0:ℝ) η,∀t w,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
     H.flow.eval t (J ((r,r),mark w))=J ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (act.eval t w)):=by
   intro r hr t w h
   have rr:((r,r):Ω)∈truePositiveNormalSquare η:=by simp [truePositiveNormalSquare,hr.1,hr.2]
   have yes:(Real.exp (κ*t)*r,Real.exp (-(κ*t))*r)∈truePositiveNormalSquare η:=by simpa only [mul_comm r] using h
   simpa only [mul_comm r] using (action (r,r) rr t yes w).symm
 obtain ⟨base,obs⟩:=c30rTod6_the_same_actual_attained_or_missing_corner_receiver_has_its_own_whole_parameter_signed_sector_and_physical_observer_before_selecting_any_filling_root adm Qe qa qb qψ gap J κ T η kp tp ep F fc id₀ pe mv i A W
 refine ⟨⟨_,base⟩,fun B bp=>obs 1 1 B zero_lt_one zero_lt_one bp,?_⟩
 intro lo' lower raw yRaw
 exact c30rTod6_the_same_marked_material_clock_of_either_mixed_finite_end_supplies_the_entire_punctured_support_reader_for_its_actual_compact_fillings adm e mark J κ η lo' ep act fl (fun r hr=>event r (lower.trans_lt hr)) i A i atI raw yRaw
end
end EMClassification.C30RSeatEnds

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Manifold Topology ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod6NativeSignedOriginalOrbitChartMC {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualMCCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualMCCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin

private theorem actualPhysicalAngularPeriodMC
    (adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)(D:PhysicalReferenceForOneOriginalMark R₀ i)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(ch:ChartedSpace Ω ↥i.val)(time:M→ℝ)(z:ℝ→↥i.val→M)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F i D e ch time z):
    ∃T>0,∀y,D.P.eval T y=y:=by
  rcases strong with ordinary|mixed
  · obtain ⟨up,_,T,Tp,per,ch₀,_,κ,u,Vg,n,model,_⟩:=ordinary
    have pair:∀y:↥i.val,D.P.eval (orientedStationaryTime up T) y=y:=by
      intro y
      apply Subtype.ext
      have t:orientedStationaryTime up (orientedStationaryTime up T)=T:=by cases up <;> simp [orientedStationaryTime]
      exact ((model.2.2.1 (orientedStationaryTime up T) y).trans (congrArg (fun x=>F x y.val) t)).trans (per y.val y.property)
    refine ⟨T,Tp,?_⟩
    cases up
    · intro y
      have neg:D.P.eval (-T) y=y:=by simpa [orientedStationaryTime] using pair y
      calc
        D.P.eval T y=D.P.eval T (D.P.eval (-T) y):=congrArg (D.P.eval T) neg.symm
        _=D.P.eval (T+ -T) y:=(D.P.add _ _ _).symm
        _=y:=by rw [add_neg_cancel,D.P.zero]
    · simpa [orientedStationaryTime] using pair
  · obtain ⟨_,_,_,_,_,_,_,_,_,kind⟩:=mixed
    rcases kind with h|h
    · obtain ⟨_,_,_,packet⟩:=h
      obtain ⟨_,_,_,_,T,_,_,_,_,_,_,tp,_,_,_,per,_⟩:=packet
      exact ⟨T,tp,per⟩
    · obtain ⟨_,_,packet⟩:=h
      obtain ⟨_,_,_,_,T,_,_,_,_,_,_,tp,_,_,_,per,_⟩:=packet
      exact ⟨T,tp,per⟩

def C30RTod6TheOriginalPositiveAngularBookOwnsAllItsTrueUnscaledFiniteSpacetimeCharts
 {Y₀:Type*}[TopologicalSpace Y₀][ChartedSpace Ω Y₀]
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(e:OpenPartialHomeomorph Q (ℝ×Y₀))
 (P act:StationaryFlow Y₀)(speed κ l:ℝ):Prop:=
 ∀a:Y₀,∃(k:OpenPartialHomeomorph Y₀ Ω)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(W:Opens E)(σ μ ν:ℝ),
 σ=speed ∧ σ^2=1 ∧ 0<μ ∧ 0<ν ∧ μ*ν=1 ∧ c30rTod6NativeFiniteClockPhase act speed σ=P ∧
 a∈k.source ∧ ContMDiffOn PC PC ∞ k.symm k.target ∧
 C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k P X g g₁ W κ μ ν σ l (k a)

private theorem realPhysicalRotationEqualityMC {Y₀:Type*}(P Q':StationaryFlow Y₀)(h:∀t y,P.eval t y=Q'.eval t y):P=Q':=by
 cases P;cases Q';congr;funext t y;exact h t y

theorem c30rTod6_the_actual_registered_ordinary_and_mixed_positive_caps_themselves_pay_the_complete_signed_unscaled_geometry_and_full_time_flight_for_the_original_uncut_section
    [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)(original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(kp:0<κ)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F i D original U.charted U.time.t j₀)
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    C30RTod6TheOriginalPositiveAngularBookOwnsAllItsTrueUnscaledFiniteSpacetimeCharts N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase physical
  have read (σ:ℝ)(sign:σ^2=1)(pa:phase.action=D.P)(sp:phase.ang=σ) (t:ℝ)(y:↥i.val):
      (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ).eval t y=D.P.eval t y:=by
    change phase.action.eval (phase.ang*(σ*t)) y=D.P.eval t y
    rw [pa,sp,←mul_assoc,←sq,sign,one_mul]
  rcases physical with ordinary|bothMixed
  · obtain ⟨up,T,u,V,nm,model,tp,per,_,_,branch⟩:=ordinary
    rcases branch with ⟨bad,_⟩|⟨_,_,_,pa,sp,_,zeroEq,_⟩
    · exact ((ne_of_gt kp) bad).elim
    let J₀:=fun(r:ℝ)(w:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • nm w)
    let σ:=orientedStationaryTime up 1
    let μ:=Real.sqrt (κ/2)
    have mp:0<μ:=Real.sqrt_pos.mpr (by positivity)
    have ss:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
    have here(r:ℝ)(hr:l<r)(y:↥i.val):
        (N₀.product (0,(book.log (some i)).symm (r,y))).val=J₀ ((κ/2)*Real.exp (-r)^2) (-((2*r-Real.log (κ/2))/(2*κ)),y):=by
      rw [same]; exact (zero r hr y).trans (zeroEq.2.2.2.2 r y)
    have phaseEq : c30rTod6NativeFiniteClockPhase phase.action phase.ang σ=D.P:=realPhysicalRotationEqualityMC _ _ (read σ ss pa sp)
    intro y
    letI:IsManifold PC ∞ ↥i.val:=model.2.1
    letI:IsManifold PC ∞ (Ang (some i)):=model.2.1
    obtain ⟨A,W,book₀⟩:=EMClassification.C30RSeatEnds.the_same_physical_ordinary_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range N₀ Qe qa qb qψ gap R₀ i up T tp D (book.ch (some i)) u V nm κ kp model (book.log (some i)) l here y
    have sign:σ=(if up then 1 else -1):=by cases up <;> rfl
    refine ⟨chartAt Ω y,actualArmSpacetimeRead J₀ κ y,W.g,A.G,W.O,σ,μ,μ⁻¹,sp.symm,ss,mp,inv_pos.mpr mp,mul_inv_cancel₀ mp.ne',phaseEq,
      mem_chart_source Ω y,contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=PC) (n:=∞) (chart_mem_atlas Ω y)),?_⟩
    rw [sign];exact book₀
  · have mixed {Z:Type uM}[TopologicalSpace Z](mark:↥i.val≃ₜZ)
         (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i))):
         C30RTod6TheOriginalPositiveAngularBookOwnsAllItsTrueUnscaledFiniteSpacetimeCharts N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l:=by
      obtain ⟨η,G₀,A₀,kp,ep,finite,event,move,phaseAct,phaseSign,dr,Γone,ar,sc,hm,data⟩:=
        c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i)) h
      letI:IsManifold PC ∞ ↥i.val:=hm
      letI:IsManifold PC ∞ (Ang (some i)):=hm
      letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
      letI:CompactSpace Z:=⟨by simpa only [mark.surjective.range_eq] using isCompact_range mark.continuous⟩
      let A:=fun c:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A₀ c)
      obtain ⟨T,tp,per⟩:=actualPhysicalAngularPeriodMC R₀ adm Qe F i D original U.charted U.time.t j₀ strong
      have pc:Continuous (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=by rw [←phaseAct];exact phase.smooth.continuous
      obtain ⟨W,_,_,_⟩:=the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits adm N₀ Qe qa qb qψ U l late mark D.P pc G₀ κ T η kp tp ep per (fun p hp s hs=>move s p hp hs) event A
      have kinv(c:Z):let k:=mark.toOpenPartialHomeomorph.trans (A c).θ;ContMDiffOn PC PC ∞ k.symm k.target:=by
        have us:=U.smooth
        rw [sameCh] at us
        have f:=the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N₀ U.chart U.low l (U.deep.le.trans late) U.target us mark (A₀ c) event
        exact f.2.2.1
      have phaseEq:c30rTod6NativeFiniteClockPhase phase.action phase.ang 1=D.P:=realPhysicalRotationEqualityMC _ _ (read 1 (by norm_num) phaseAct phaseSign)
      intro z
      let k:=mark.toOpenPartialHomeomorph.trans (A (mark z)).θ
      refine ⟨k,(A (mark z)).X,(W (mark z)).g,(A (mark z)).g,(W (mark z)).O,1,1,1,phaseSign.symm,by norm_num,zero_lt_one,zero_lt_one,one_mul _,phaseEq,
        ⟨mem_univ _,(A (mark z)).use (A (mark z)).center⟩,kinv _,?_⟩
      apply EMClassification.C30RSeatEnds.the_same_physical_mixed_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range N₀ Qe qa qb qψ gap (book.log (some i)) mark G₀ D.P κ T η l kp tp ep pc per _ _ (mark z) (A (mark z)) (W (mark z)) (A (mark z)).center
      · intro p hp t ht y
        have hq:clockedOriginalNormalMove κ t p∈truePositiveNormalSquare η:=by simpa only [clockedOriginalNormalMove,neg_mul] using ht
        have idMove:clockedOriginalNormalMove κ t p=(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2):=by
          apply Prod.ext <;> simp [clockedOriginalNormalMove,neg_mul]
        have replaceMove:=congrArg (fun q':Ω=>G₀ (q',mark (D.P.eval t y))) idMove.symm
        exact replaceMove.trans (move t p hp hq y).symm
      · intro r hr y
        rw [same];exact event r (hr) y
    rcases bothMixed with full|part
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) part
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_registered_ordinary_and_mixed_positive_caps_themselves_pay_the_complete_signed_unscaled_geometry_and_full_time_flight_for_the_original_uncut_section
