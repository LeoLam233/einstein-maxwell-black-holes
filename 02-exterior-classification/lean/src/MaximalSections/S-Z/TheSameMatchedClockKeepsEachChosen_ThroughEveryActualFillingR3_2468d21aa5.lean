import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6
import C30RTod5TheActualCofinalFillingDomainsRetainTheExactNativeInnerAngleStructuresAndBothDirectionsOfTheirTrueRoundOuterSphere
import C30RTod5OneTrueRoundOuterScreenAndTheExactlyRecordedInnerFieldsWriteTheirOwnHeterogeneousPhysicalCapGeometryR6
import C30RTod5TheTwoActualMixedPhysicalClockPacketsContinueTheirOriginalAngularScreenAndStationaryDriftIntoTheSameTrueRindlerCapWithoutAnyNewChoiceOfZeroRimR3
import C30RTod5TheBareOriginalExteriorOwnsItsActualGlobalTemporalProductAndBothFieldsInTheVerySameFourPhysicalRimPacketsR8
import C30RTod5TheSameMatchedOriginalTimeInstallsExactlyItsChosenPhysicalEndFieldsInTheirOwnReceivingAnglesOnEveryLaterFillingR2

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v} [Finite I] {Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ i:Idx,Ang i)
local notation "S₁" => ({(1:ℝ)}:Set ℝ)



set_option maxHeartbeats 0 in
/-- Each chosen cap and its native receiving chart are installed
after the *same* matched clock returns its literal physical zero
events. The attached geometric receipt is not dropped in the
existential choosing step. In particular any verified test of this
actual angular field is still a test of the installed family. -/
theorem c30rTod5_the_same_marked_clock_installs_the_specified_physical_caps_and_keeps_their_witnesses_and_receiving_angles_on_every_original_cut
    [∀i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    {old:ActualGraphNativeLogClockCollars Q Idx}
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
    (J₀:∀i:I,ℝ→Y i→M)
    (zero:C30RTod5ExactWrittenClockZeroEvents adm U J₀)
    (matchClock:C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm U J₀)
    (Witness:∀(i:I)(ch:ChartedSpace Ω (Y i)),RestActualOriginalPhysicalEndReceipt H τ→ℝ→ℝ→
      letI:=ch
      ∀ X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i), C30RTod5ActualCommonCapAngularPhase X→
        (Y i→OpenPartialHomeomorph (Y i) Ω)→Prop)
    (chooseExact:∀ i (N:RestActualOriginalPhysicalEndReceipt H τ) (l:ℝ),(U i).cut≤l→
      (∀s>l,∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y)→
      letI:= (U i).charted
      ∃ (κ:ℝ)(X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:Y i→OpenPartialHomeomorph (Y i) Ω),
        0≤κ ∧ Witness i (U i).charted N l κ X phase θ ∧
        (∀j,j∈(θ j).source) ∧
        (∀j,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (θ j) (θ j).source) ∧
        ∀j,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (θ j).symm (θ j).target)
    (Q₀:ActualNormalizedErnstPotentials H)(p₀:Bool×Q)(j₀:Aw)
    (z:Ang none)(pc:IsPreconnected (univ:Set Q)):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (C:ActualGraphNativeLogClockCollars Q Idx)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
      (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
      (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (κ:I→ℝ),
      ContMDiffOn STModel RModel ∞ T H.outside ∧
      (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains adm k eAF r ∧
      (B.log none).source=eAF.source ∧
      (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
      (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
      C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
      letI : ∀ i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
      letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
      letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
      ∃ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
        (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
        (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
        (∀ i,Witness i (B.ch (some i)) N (a (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀s y,G.Γ none s y=1 ∧ G.γ none s y=c30rTod5ActualOuterIntrinsicRoundGram (fun x:Ang none=>x.down) y ∧
          G.Yfield none s y=0 ∧ G.Wfield none s y=0) ∧
        (∀ i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
          G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y) ∧
        let kind:Idx→C30RTod5OriginalCapType:=fun j=>j.elim .asymptoticallyFlat
          (fun i=>if κ i=0 then .degenerate else .nondegenerate)
        let curv:Idx→ℝ:=fun j=>j.elim 0 κ
        C30RTod5NativeCofinalPhysicalCapsAreInstalled C B a L N Q₀ G kind curv p₀ j₀:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨C,eAF,k,r,N,T,rp,tar,oroom,odepth,os,oi,oread,native,inner,tS,future,tRead,
    sameA,sameM,sameE,sameB,sameT,sameInv,a,late,afgerm,itgerm,tzero⟩:=matchClock
  have zz(i:I)(s:ℝ)(h:a (some i)<s)(y:Y i):
      (N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y:=by
    have ell:(U i).cut≤a (some i):=by rw [←(inner i).2.1];exact late (some i)
    obtain ⟨Y,ye,Y0⟩:=zero i s (ell.trans_lt h) y
    let p:H.actualOutsideOpen:=⟨J₀ i s y,Y⟩
    have r:N.product.symm p=(0,(U i).chart.symm (s,y)):=(tRead p).trans (Prod.ext (tzero i s h y) ye.symm)
    have eq:N.product (0,(U i).chart.symm (s,y))=p:=
      (congrArg N.product r).symm.trans (N.product.apply_symm_apply p)
    exact congrArg (fun z:H.actualOutsideOpen=>z.val) eq
  obtain ⟨B,L,src,outerRead,logs,chIn,outerSmooth,dom⟩:=
    c30rTod5_the_actual_cofinal_terminal_domains_keep_their_exact_inner_native_atlas_and_both_true_outer_round_directions
      adm old U C eAF r a tar oroom odepth ⟨os,oi⟩ inner
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  let Choice (i:I)(ch:ChartedSpace Ω (Y i)):Prop:=
    letI:=ch
    ∃ (κ:ℝ)(X:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
      (phase:C30RTod5ActualCommonCapAngularPhase X)(θ:Y i→OpenPartialHomeomorph (Y i) Ω),
      0≤κ ∧ Witness i ch N (a (some i)) κ X phase θ ∧
      (∀j,j∈(θ j).source) ∧
      (∀j,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (θ j) (θ j).source) ∧
      ∀j,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (θ j).symm (θ j).target
  have choice(i:I):Choice i (B.ch (some i)):=by
    have ell:(U i).cut≤a (some i):=by rw [←(inner i).2.1];exact late (some i)
    exact (congrArg (Choice i) (chIn i)).mpr (chooseExact i N (a (some i)) ell (zz i))
  unfold Choice at choice
  choose κ X phase θ kPos spec covered smooth inverse using choice
  let Θ:(i:Idx)→Ang i→OpenPartialHomeomorph (Ang i) Ω
    | none=>B.angle none
    | some i=>θ i
  have self:∀i y,y∈(Θ i y).source:=by
    intro i y;cases i with
    | none=>exact B.angleCover none y
    | some i=>exact covered i y
  have es:∀i y,ContMDiffOn 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) ∞ (Θ i y) (Θ i y).source:=by
    intro i y;cases i with
    | none=>exact B.angleSmooth none y
    | some i=>exact smooth i y
  have ei:∀i y,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Nov i) ∞ (Θ i y).symm (Θ i y).target:=by
    intro i y;cases i with
    | none=>exact B.angleInvSmooth none y
    | some i=>exact inverse i y
  have room:∀i,(C.room i:Set Q)=(B.log i).source:=by
    intro i;cases i with
    | none=>exact oroom.trans src.symm
    | some i=>exact (inner i).1.trans (congrArg (fun g:OpenPartialHomeomorph Q (ℝ×Y i)=>g.source) (logs i)).symm
  have depth:∀i,C.depth i=fun q=>(B.log i q).1:=by
    intro i;cases i with
    | none=>exact odepth.trans (funext (fun q=>(congrArg Prod.fst (outerRead q)).symm))
    | some i=>
      have o:=(inner i).2.2
      rw [logs i]
      exact o
  let B':=B.withItsOwnGenuineReceivingAngles Θ self es ei
  obtain ⟨dom',G,out,inside,filled⟩:=
    c30rTod5_the_fixed_matched_original_time_installs_the_very_same_chosen_cap_fields_in_their_actual_receiving_angles_for_every_late_cut
      C B room depth Θ self es ei outerSmooth X a L z pc N Q₀ T tS tRead future κ kPos p₀ j₀
  refine ⟨C,N,T,eAF,k,r,B',a,L,κ,tS,tRead,native,src,outerRead,(fun i=>⟨logs i,chIn i⟩),zz,dom',
    X,phase,G,?_,out,inside,filled⟩
  intro i
  exact spec i

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_marked_clock_installs_the_specified_physical_caps_and_keeps_their_witnesses_and_receiving_angles_on_every_original_cut
