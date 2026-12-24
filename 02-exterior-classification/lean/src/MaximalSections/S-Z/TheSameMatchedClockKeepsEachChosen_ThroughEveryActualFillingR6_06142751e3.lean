import C30RTod5TheSameActualMatchedStationaryProductKeepsOneRestrictedHarmonicCartesianZeroSectionAndItsOriginalInnerRooms
import C30RTod5TheOneCofinalCompactDoubleCarriesItsActualHarmonicRindlerAndExtremeCapsInTheirOriginalAnglesAndTrueRadialUnitsR6
import C30RTod5OneTrueRoundOuterScreenAndTheExactlyRecordedInnerFieldsWriteTheirOwnHeterogeneousPhysicalCapGeometryR6
import C30RTod5TheTwoActualMixedPhysicalClockPacketsContinueTheirOriginalAngularScreenAndStationaryDriftIntoTheSameTrueRindlerCapWithoutAnyNewChoiceOfZeroRimR3
import C30RTod5TheBareOriginalExteriorOwnsItsActualGlobalTemporalProductAndBothFieldsInTheVerySameFourPhysicalRimPacketsR8
import C30RTod5TheSameMatchedOriginalTimeInstallsExactlyItsChosenPhysicalEndFieldsInTheirOwnReceivingAnglesOnEveryLaterFillingR2
import C30RTod5TheActualMatchedRimPacketsGiveTheWholeCofinalFillingAtlasTogetherWithTheExactPhysicalCappingAndSwitchScales
import C30RTod5TheSameActualTerminalChartKeepsBothTheNativeInnerAngleStructuresAndTheTrueRoundOuterSphereSmoothlyR3

namespace EMClassification.Tod4
open Set Filter Function Topology 
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v} {Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)



theorem c30rTod5_the_actual_cofinal_terminal_domains_keep_their_exact_inner_native_atlas_and_both_true_outer_round_directions_and_their_actual_manifold_instances
    [Finite I][∀i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (C₀:ActualGraphNativeLogClockCollars Q Idx)
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) C₀ (some i))
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (outer:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)(m:Idx→ℝ)
    (ot:outer.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere))
    (oroom:(C.room none:Set Q)=outer.source)(odepth:C.depth none=(fun q=>(outer q).1))
    (oSmooth:letI:=H.actualOrbitChartedSpace
      letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ outer outer.source ∧
        ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ outer.symm outer.target)
    (inner:∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.start (some i)=(U i).cut ∧
      C.depth (some i)=fun q=>((U i).chart q).1):
    letI:=H.actualOrbitChartedSpace
    ∃ (A:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(L:(ℝ×Ω)≃L[ℝ]SpaceModel),
      (A.log none).source=outer.source ∧ (∀q,A.log none q=((outer q).1,ULift.up (outer q).2)) ∧
      (∀i,A.log (some i)=(U i).chart) ∧
      (∀i,A.ch (some i)=(U i).charted) ∧
      (letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (C30RTod5SharpRimAngle Y (none:Idx)):=A.ch none
       letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ULift.{u} ActualEndUnitSphere):=A.ch none
       let E:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
       let F : C30RTod5SharpRimAngle Y (none:Idx) ≃ₜ ActualEndUnitSphere := Homeomorph.ulift
       ContMDiff E (𝓡 2) ∞ (F:C30RTod5SharpRimAngle Y none→ActualEndUnitSphere) ∧
         ContMDiff (𝓡 2) E ∞ (F.symm:ActualEndUnitSphere→C30RTod5SharpRimAngle Y none)) ∧
      (letI:=A.ch
       ∀j:Idx,IsManifold 𝓘(ℝ,C30RTod5SharpRimVectorModel j) ∞ (C30RTod5SharpRimAngle Y j)) ∧
      C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C A m L:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:SimplyConnectedSpace H.actualOutsideOpen:=H.actualOutside_simplyConnected
  obtain ⟨_,_,product,productSmooth,_,_,_⟩:=H.actualSmoothAffineProduct
  have surj:Surjective (fun x:H.actualOutsideOpen=>(product x).2):=by
    intro z
    exact ⟨product.symm (0,z),congrArg Prod.snd (product.apply_symm_apply (0,z))⟩
  have pre:IsPreconnected (univ:Set Q):=by
    have h:=isPreconnected_univ.image (fun x:H.actualOutsideOpen=>(product x).2)
      (continuous_snd.comp productSmooth.continuous).continuousOn
    rw [image_univ,surj.range_eq] at h
    exact h
  letI:PreconnectedSpace Q:=⟨pre⟩
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀i,ChartedSpace Ω (Y i):=fun i=>(U i).charted
  letI:∀i,IsManifold 𝓘(ℝ,Ω) ∞ (Y i):=fun i=>(U i).manifold
  obtain ⟨A,_,_,src,depth,inside,chEq,_,angMan,_,_,so,si⟩:=
    c30rTod5_the_same_actual_inner_and_outer_packets_retains_their_given_angle_models_and_literal_terminal_readers
      Y outer (Real.log B) ot oSmooth.1 oSmooth.2 (fun i=>(U i).chart) (fun i=>(U i).low)
      (fun i=>(U i).target) (fun i=>(U i).smooth.1) (fun i=>(U i).smooth.2)
  letI:=A.ch
  have room(i:Idx):(C.room i:Set Q)=(A.log i).source:=by
    cases i with
    | none=>exact oroom.trans src.symm
    | some i=>rw [inside i];exact (inner i).1
  have read(i:Idx):C.depth i=(fun q=>(A.log i q).1):=by
    cases i with
    | none=>
      funext q
      exact (congrFun odepth q).trans (congrArg Prod.fst (depth q)).symm
    | some i=>rw [inside i];exact (inner i).2.2
  let L:(ℝ×Ω)≃L[ℝ]SpaceModel:=ContinuousLinearEquiv.ofFinrankEq (by
    simp [SpaceModel,Module.finrank_prod])
  obtain ⟨v,v₀⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel 0
  let y₀:ActualEndUnitSphere:=⟨‖v‖⁻¹ • v,by
    change dist (‖v‖⁻¹ • v) (0:SpaceModel)=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr v₀.le),inv_mul_cancel₀ v₀.ne']⟩
  refine ⟨A,L,src,depth,inside,chEq,⟨so,si⟩,angMan,?_⟩
  exact c30rTod5_one_genuine_cofinal_sequence_has_its_actual_full_signed_gap_and_exact_prescribed_physical_ratios
    C A.log A.base m A.target room read c30rTod5IsOriginalAFLabel A.angle
    (fun i y=>⟨y,A.angleCover i y⟩) A.logSmooth A.invSmooth A.angleSmooth A.angleInvSmooth
    L none (ULift.up y₀)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_cofinal_terminal_domains_keep_their_exact_inner_native_atlas_and_both_true_outer_round_directions_and_their_actual_manifold_instances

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
theorem c30rTod5_the_same_marked_clock_installs_its_exact_selected_caps_on_each_original_cut_and_uses_its_own_actual_harmonic_zero_section_with_the_same_actual_comparison_atlases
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
      (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
        0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
      0<r ∧
      C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
      (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
      N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
      N.twist=adm.twist ∧ (∀q,N.A.inverseChart q=adm.A.inverseChart q) ∧
      (B.log none).source=eAF.source ∧
      (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
      (letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
       let I₂:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
       let F:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
       ContMDiff I₂ (𝓡 2) ∞ (F:Ang none→ActualEndUnitSphere) ∧
        ContMDiff (𝓡 2) I₂ ∞ (F.symm:ActualEndUnitSphere→Ang none)) ∧
      (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
      (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
      (∀i,(C.room i:Set Q)=(B.log i).source) ∧
      (letI:=B.ch;∀j:Idx,IsManifold 𝓘(ℝ,Nov j) ∞ (Ang j)) ∧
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
  obtain ⟨C₀,e₀,k₀,r₀,N,T,rp₀,tar₀,oroom₀,odepth₀,os₀,oi₀,oread₀,native₀,inner₀,tS,future,tRead,
    sameA,sameM,sameE,sameB,sameT,sameInv,a₀,late₀,afgerm,itgerm,tzero⟩:=matchClock
  obtain ⟨C,eAF,k,r,rGrow,oroom,odepth,tar,os,oi,oread,native,innerBook,_,_,_,_⟩:=
    c30rTod5_the_same_original_matched_product_uses_its_harmonic_cartesian_writer_as_its_real_zero_cut_after_a_single_outer_restriction
      adm N T C₀ e₀ k₀ r₀ (a₀ none) rp₀ native₀ tar₀ oroom₀ odepth₀ oread₀ os₀ oi₀ tRead afgerm sameA sameM sameInv
  let a:Idx→ℝ:=fun j=>j.elim (max (C.start none) (a₀ none)) (fun i=>a₀ (some i))
  have rp:0<r:=rp₀.trans rGrow
  have inner:∀i:I,(C.room (some i):Set Q)=(U i).chart.source ∧
      C.start (some i)=(U i).cut ∧ C.depth (some i)=fun q=>((U i).chart q).1:=by
    intro i
    rw [(innerBook i).1,(innerBook i).2.1,(innerBook i).2.2]
    exact inner₀ i
  have late:∀i:Idx,C.start i≤a i:=by
    intro i
    cases i with
    | none=>exact le_max_left _ _
    | some i=>
      change C.start (some i)≤a₀ (some i)
      rw [(innerBook i).2.1]
      exact late₀ (some i)
  have zz(i:I)(s:ℝ)(h:a (some i)<s)(y:Y i):
      (N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y:=by
    have ell:(U i).cut≤a (some i):=by rw [←(inner i).2.1];exact late (some i)
    obtain ⟨Y,ye,Y0⟩:=zero i s (ell.trans_lt h) y
    let p:H.actualOutsideOpen:=⟨J₀ i s y,Y⟩
    have r:N.product.symm p=(0,(U i).chart.symm (s,y)):=(tRead p).trans (Prod.ext (tzero i s h y) ye.symm)
    have eq:N.product (0,(U i).chart.symm (s,y))=p:=
      (congrArg N.product r).symm.trans (N.product.apply_symm_apply p)
    exact congrArg (fun z:H.actualOutsideOpen=>z.val) eq
  obtain ⟨B,L,src,outerRead,logs,chIn,outerSmooth,angMan,dom⟩:=
    c30rTod5_the_actual_cofinal_terminal_domains_keep_their_exact_inner_native_atlas_and_both_true_outer_round_directions_and_their_actual_manifold_instances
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
  refine ⟨C,N,T,eAF,k,r,B',a,L,κ,tS,tRead,future,rp,native,oread,sameA,sameM,sameE,sameB,sameT,sameInv,
    src,outerRead,outerSmooth,(fun i=>⟨logs i,chIn i⟩),zz,room,angMan,dom',
    X,phase,G,?_,out,inside,filled⟩
  intro i
  exact spec i

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_marked_clock_installs_its_exact_selected_caps_on_each_original_cut_and_uses_its_own_actual_harmonic_zero_section_with_the_same_actual_comparison_atlases