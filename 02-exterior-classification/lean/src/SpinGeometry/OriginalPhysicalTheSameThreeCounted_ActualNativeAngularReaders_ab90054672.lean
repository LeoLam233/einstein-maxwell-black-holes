import C30RTod6TheRawOriginalFieldsAlreadyRegisteredByTheFinalSectionPayItsSignedPositiveSpacetimeSectorsAndItsLiteralNativeTravelWithoutNewCapData
import C30RSeatSpin.OriginalPhysicalTheSamePrescribedMixedRindlerPatchConfirmsItsOwnPositiveSectorAndAllOriginalPhysicalFourRowsR3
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
local instance c30rTod2NativeOriginalOrbitChartWithRawFiniteFields {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6ActualMFCarrier (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6ActualMFCarrier R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinClifford Tod3.SpinEnd

/-- Retain the original physical fields on the very writer used by the
actual signed sector. No exterior event at its material zero is assumed. -/
def C30RTod2PrescribedFiniteWriterHasItsOwnActualRawPhysicalFields
    (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(p:E):Prop:=
  ∃(O:Opens E)(g f:Cov2)(V:E→E),p∈O ∧ actualGraphFaceMetricPull g=g ∧ actualGraphFaceMetricPull f=f ∧
    (∀z∈O,actualFaceReflectLinear (V z)=V (actualFaceReflectLinear z)) ∧
    (∀z∈O,z 0=0→z 1=0→c30rTod6PhysicalEndMixedRows g f (writtenKillingTwo g V) z) ∧
    (∀z∈O,(g z).det<0) ∧
    (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) O ∧ ContDiffOn ℝ ∞ (fun z=>f z i j) O) ∧ ContDiffOn ℝ ∞ V O ∧
    ∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
      g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧
      f z=restMassActualNativeSpacetimeTensorPull X H.F z ∧ mfderiv STModel STModel X z (V z)=H.T (X z) ∧
      writtenKillingTwo g V z=restMassActualNativeSpacetimeTensorPull X (actualExteriorOne (fun q=>H.g q (H.T q))) z

def C30RTod2ThePositiveAngularBookKeepsItsActualPhysicalFourFieldSectorsAndBothNativeChartDirections
    {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(act phase:StationaryFlow Y)(sg κ lo:ℝ):Prop:=
  ∀y:Y,∃(k:OpenPartialHomeomorph Y Ω)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(O:Opens E)(σ μ ν:ℝ),
    σ=sg ∧ σ^2=1 ∧ 0<μ ∧ 0<ν ∧ μ*ν=1 ∧
    c30rTod6NativeFiniteClockPhase phase sg σ=act ∧
    y∈k.source ∧ ContMDiffOn PC PC ∞ k.symm k.target ∧ ContMDiffOn PC PC ∞ k k.source ∧
    C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k act X g g₁ O κ μ ν σ lo (k y) ∧
    C30RTod2PrescribedFiniteWriterHasItsOwnActualRawPhysicalFields H X (c30rTod5LiftArmScreen (k y))
private theorem actualPhysicalAngularPeriodFromOriginalFourFieldsMF
    
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)(D:PhysicalReferenceForOneOriginalMark R₀ i)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(time:M→ℝ)(z:ℝ→↥i.val→M)
    (strong:OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R₀ F i D e time z):
    ∃T>0,∀y,D.P.eval T y=y:=by
  rcases strong with ordinary|mixed
  · obtain ⟨up,_,T,Tp,per,ch₀,κ,u,Vg,n,model,_⟩:=ordinary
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
private theorem realPhysicalRotationEqualityMF {Y₀:Type*}(P Q':StationaryFlow Y₀)(h:∀t y,P.eval t y=Q'.eval t y):P=Q':=by
 cases P;cases Q';congr;funext t y;exact h t y
theorem c30rTod2_the_original_selected_ordinary_and_both_mixed_caps_supply_their_actual_sector_and_same_original_signed_four_field_writer
    [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)(original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(kp:0<κ)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)
    (strong:OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R₀ F i D original U.time.t j₀)
    (gap:∀q:Q,c30rOriginalF H (N₀.product (0,q)).val<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    C30RTod2ThePositiveAngularBookKeepsItsActualPhysicalFourFieldSectorsAndBothNativeChartDirections N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l ∧
    C30RTod5ActualOldInnerPhysicalTravel N₀ (book.log (some i)) l κ X phase:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase physical
  refine ⟨?_,(c30rTod6_the_ordinary_and_both_mixed_members_of_the_original_final_section_pay_the_same_unscaled_signed_sectors_and_original_timelike_travel_from_the_already_counted_four_fields R₀ adm N₀ Qe qa qb qψ F i D original U j₀ l κ kp late book same sameCh zero strong gap X phase physical).2⟩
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
    have phaseEq : c30rTod6NativeFiniteClockPhase phase.action phase.ang σ=D.P:=realPhysicalRotationEqualityMF _ _ (read σ ss pa sp)
    intro y
    letI:IsManifold PC ∞ ↥i.val:=model.2.1
    letI:IsManifold PC ∞ (Ang (some i)):=model.2.1
    obtain ⟨A,W,book₀⟩:=EMClassification.C30RSeatEnds.the_same_physical_ordinary_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range N₀ Qe qa qb qψ gap R₀ i up T tp D (book.ch (some i)) u V nm κ kp model (book.log (some i)) l here y
    have sign:σ=(if up then 1 else -1):=by cases up <;> rfl
    have inChart:=IsManifold.subset_maximalAtlas (I:=PC) (n:=∞) (chart_mem_atlas Ω y)
    refine ⟨chartAt Ω y,actualArmSpacetimeRead J₀ κ y,W.g,A.G,W.O,σ,μ,μ⁻¹,sp.symm,ss,mp,inv_pos.mpr mp,mul_inv_cancel₀ mp.ne',phaseEq,
      mem_chart_source Ω y,contMDiffOn_symm_of_mem_maximalAtlas inChart,contMDiffOn_of_mem_maximalAtlas inChart,?_,?_⟩
    · rw [sign]; exact book₀
    obtain ⟨A₁,O,po,_,igs,ifs,par,mix,nd,slots,vs,phys⟩:=
      EMClassification.C30RSeatEnds.c30rTod2_the_same_original_ordinary_Gaussian_writer_keeps_its_even_stationary_vector_and_all_true_four_mixed_rows_on_its_whole_physical_open_room
        R₀ i up T tp D (book.ch (some i)) u V nm κ kp model y
    let v:=genuineMaterialActionGenerator (originalSignedAngularBoostInTheTrueMaterialPlane up κ
      (fun w:ℝ×↥i.val=>D.P.eval w.1 w.2) y)
    refine ⟨O,actualFaceNullBlendedMetric A₁.G,actualFaceNullBlendedMetric A₁.F,v,?_,igs,ifs,par,mix,nd,slots,vs,phys⟩
    have foot:nativeArmOriginalCenter y=c30rTod5LiftArmScreen ((chartAt Ω y) y):=rfl
    exact foot ▸ po
  · have mixed {Z:Type uM}[TopologicalSpace Z](mark:↥i.val≃ₜZ)
         (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_} adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i))):
         C30RTod2ThePositiveAngularBookKeepsItsActualPhysicalFourFieldSectorsAndBothNativeChartDirections N₀ Qe (book.log (some i)) D.P phase.action phase.ang κ l:=by
      obtain ⟨η,G₀,A₀,kp,ep,finite,event,move,phaseAct,phaseSign,dr,Γone,ar,sc,hm,data⟩:=
        c30r_the_fixed_mixed_terminal_cap_and_its_own_two_normal_physical_writer_pay_a_single_finite_system_of_real_receiving_bodies_for_the_installed_and_retained_curvatures_and_the_entire_installed_first_jet adm N₀ Qe R₀ i U.chart (book.ch (some i)) l mark D κ X phase (book.angle (some i)) h
      letI:IsManifold PC ∞ ↥i.val:=hm
      letI:IsManifold PC ∞ (Ang (some i)):=hm
      letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
      letI:CompactSpace Z:=⟨by simpa only [mark.surjective.range_eq] using isCompact_range mark.continuous⟩
      let A:=fun c:Z=>originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A₀ c)
      obtain ⟨T,tp,per⟩:=actualPhysicalAngularPeriodFromOriginalFourFieldsMF R₀ F i D original U.time.t j₀ strong
      have pc:Continuous (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2):=by rw [←phaseAct];exact phase.smooth.continuous
      obtain ⟨W,_,_,_⟩:=the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits adm N₀ Qe qa qb qψ U l late mark D.P pc G₀ κ T η kp tp ep per (fun p hp s hs=>move s p hp hs) event A
      have directions(c:Z):let k:=mark.toOpenPartialHomeomorph.trans (A c).θ;
          ContMDiffOn PC PC ∞ k k.source ∧ ContMDiffOn PC PC ∞ k.symm k.target:=by
        have us:=U.smooth
        rw [sameCh] at us
        have f:=the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen N₀ U.chart U.low l (U.deep.le.trans late) U.target us mark (A₀ c) event
        exact ⟨f.2.1,f.2.2.1⟩
      have phaseEq:c30rTod6NativeFiniteClockPhase phase.action phase.ang 1=D.P:=
        realPhysicalRotationEqualityMF _ _ (read 1 (by norm_num) phaseAct phaseSign)
      intro z
      let k:=mark.toOpenPartialHomeomorph.trans (A (mark z)).θ
      have flowReads(p:Ω)(hp:p∈truePositiveNormalSquare η)(t:ℝ)
          (ht:(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2)∈truePositiveNormalSquare η)(y:↥i.val):
          G₀ ((Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2),mark (D.P.eval t y))=H.flow.eval t (G₀ (p,mark y)):=by
        have hq:clockedOriginalNormalMove κ t p∈truePositiveNormalSquare η:=by simpa only [clockedOriginalNormalMove,neg_mul] using ht
        have idMove:clockedOriginalNormalMove κ t p=(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2):=by
          apply Prod.ext <;> simp [clockedOriginalNormalMove,neg_mul]
        have replaceMove:=congrArg (fun q':Ω=>G₀ (q',mark (D.P.eval t y))) idMove.symm
        exact replaceMove.trans (move t p hp hq y).symm
      have atZero(r:ℝ)(hr:l<r)(y:↥i.val):
          (N₀.product (0,(book.log (some i)).symm (r,y))).val=G₀ ((Real.exp (-r),Real.exp (-r)),mark y):=by
        rw [same]; exact event r hr y
      obtain ⟨sector,O,po,_,gEven,fEven,par,mix,nd,slots,vs,phys⟩:=
        EMClassification.C30RSeatEnds.c30rTod2_the_very_same_original_mixed_patch_has_its_true_positive_material_sector_and_its_original_full_signed_Killing_and_Maxwell_rows
          N₀ Qe qa qb qψ gap (book.log (some i)) mark G₀ D.P κ T η l kp tp ep pc per flowReads atZero
          (mark z) (A (mark z)) (W (mark z)) (A (mark z)).center
      refine ⟨k,(A (mark z)).X,(W (mark z)).g,(A (mark z)).g,(W (mark z)).O,1,1,1,phaseSign.symm,by norm_num,
        zero_lt_one,zero_lt_one,one_mul _,phaseEq,
        ⟨mem_univ _,(A (mark z)).use (A (mark z)).center⟩,(directions _).2,(directions _).1,sector,?_⟩
      refine ⟨O,_,_,_,po,gEven,fEven,par,?_,nd,slots,vs,phys⟩
      intro q qo q0 q1
      apply mix q qo
      exact actualFaceReflectLinear_fixes_axis q (by simp [actualGraphNormalRadius,q0,q1])
    rcases bothMixed with full|part
    · obtain ⟨O,t,incl,embed,h⟩:=full
      exact mixed embed.isEmbedding.toHomeomorph h
    · exact mixed (Homeomorph.refl _) part
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_original_selected_ordinary_and_both_mixed_caps_supply_their_actual_sector_and_same_original_signed_four_field_writer
