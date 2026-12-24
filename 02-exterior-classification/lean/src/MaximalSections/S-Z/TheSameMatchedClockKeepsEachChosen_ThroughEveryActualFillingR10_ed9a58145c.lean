import C30RTod5TheSameMatchedClockKeepsEachChosenPhysicalCapItsExactReceivingAngleAndItsOwnNativeGeometricWitnessThroughEveryActualFillingR6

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



variable [Finite I]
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
theorem c30rTod5_the_same_marked_clock_installs_its_exact_selected_caps_on_each_original_cut_with_its_literal_original_end_depth_early_bound_and_the_same_comparison_atlases_and_its_unchanged_canonical_Ernst_values_and_the_original_inner_clock_germs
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
      N.electric=adm.electric→N.magnetic=adm.magnetic→N.twist=adm.twist→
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
      (∀i (p:H.actualOutsideOpen),H.actualOrbitProjection p∈(B.log (some i)).source→
        a (some i)<(B.log (some i) (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val](U i).time.t) ∧
      (∀i,(C.room i:Set Q)=(B.log i).source) ∧
      (∀i,C.depth i=fun q=>(B.log i q).1) ∧
      (∀i,C.start i≤a i) ∧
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
    exact (congrArg (Choice i) (chIn i)).mpr (chooseExact i N (a (some i)) ell sameE sameB sameT (zz i))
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
  have it(i:I)(p:H.actualOutsideOpen)(pB:H.actualOrbitProjection p∈(B'.log (some i)).source)
      (deep:a (some i)<(B'.log (some i) (H.actualOrbitProjection p)).1):T=ᶠ[𝓝 p.val](U i).time.t:=by
    let q:=H.actualOrbitProjection p
    apply itgerm i p
    change q∈(C₀.room (some i):Set Q) ∧ a₀ (some i)<C₀.depth (some i) q
    have eB:B'.log (some i)=(U i).chart:=logs i
    rw [(inner₀ i).1,(inner₀ i).2.2]
    exact ⟨eB ▸ pB,by rw [←eB];exact deep⟩
  refine ⟨C,N,T,eAF,k,r,B',a,L,κ,tS,tRead,future,rp,native,oread,sameA,sameM,sameE,sameB,sameT,sameInv,
    src,outerRead,outerSmooth,(fun i=>⟨logs i,chIn i⟩),zz,it,room,depth,late,angMan,dom',
    X,phase,G,?_,out,inside,filled⟩
  intro i
  exact spec i

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_marked_clock_installs_its_exact_selected_caps_on_each_original_cut_with_its_literal_original_end_depth_early_bound_and_the_same_comparison_atlases_and_its_unchanged_canonical_Ernst_values_and_the_original_inner_clock_germs
