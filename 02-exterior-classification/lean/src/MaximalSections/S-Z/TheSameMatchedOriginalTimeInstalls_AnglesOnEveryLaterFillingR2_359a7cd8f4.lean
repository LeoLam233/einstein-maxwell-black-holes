import C30RTod5TheWholeCofinalPhysicalFillingCanUseItsOwnReceivingAnglesWithoutChangingOneOriginalLogarithmOrClockR2
import C30RTod5TheActualMatchedOriginalClockAndItsOwnEndPhasesPayOneWholeTrueCofinalPhysicalFillingFamilyR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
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
variable {I:Type v} [Finite I] {Y:I→Type u}[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))
local notation "Aw" => (Σ i:Idx,Ang i)
local notation "E₂" => (EuclideanSpace ℝ (Fin 2))

/-- Use the chosen cap fields, not an erased existential recipe.
In particular each exact receiving angle and the overlap rule that
read the original metric can be retained across the whole cofinal
exhaustion. This changes neither the product nor any physical
logarithm, parameter, or zero-time event. -/
theorem c30rTod5_the_fixed_matched_original_time_installs_the_very_same_chosen_cap_fields_in_their_actual_receiving_angles_for_every_late_cut
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (room:letI:=H.actualOrbitChartedSpace;∀i,(C.room i:Set Q)=(B.log i).source)
    (depth:letI:=H.actualOrbitChartedSpace;∀i,C.depth i=fun q=>(B.log i q).1)
    (θ:∀i:Idx,Ang i→OpenPartialHomeomorph (Ang i) Ω)
    (covers:∀i y,y∈(θ i y).source)
    (smooth:letI:=H.actualOrbitChartedSpace;letI:=B.ch;∀i y,
      ContMDiffOn 𝓘(ℝ,Nov i) 𝓘(ℝ,Ω) ∞ (θ i y) (θ i y).source)
    (inv:letI:=H.actualOrbitChartedSpace;letI:=B.ch;∀i y,
      ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Nov i) ∞ (θ i y).symm (θ i y).target)
    (outerSmooth:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
      letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
      letI:ChartedSpace E₂ (Ang none):=B.ch none
      let F:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
      ContMDiff 𝓘(ℝ,E₂) (𝓡 2) ∞ (F:Ang none→ActualEndUnitSphere) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ,E₂) ∞ (F.symm:ActualEndUnitSphere→Ang none))
    (X:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
      ∀i:I,letI:ChartedSpace Ω (Y i):=B.ch (some i);C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
    (m:Idx→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(z:Ang none)(pc:IsPreconnected (univ:Set Q))
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q₀:ActualNormalizedErnstPotentials H)
    (time:M→ℝ)(tS:ContMDiffOn STModel RModel ∞ time H.outside)
    (tR:∀p:H.actualOutsideOpen,D.product.symm p=(time p.val,H.actualOrbitProjection p))
    (future:∀p∈H.outside,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
      0<actualStationaryRealTangent (mfderiv STModel RModel time p v))
    (κ:I→ℝ)(kp:∀i,0≤κ i)(old:Bool×Q)(terminal:Aw):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    let B':=B.withItsOwnGenuineReceivingAngles θ covers smooth inv
    let k:Idx→ℝ:=fun j=>j.elim 0 κ
    let kind:Idx→C30RTod5OriginalCapType:=fun j=>j.elim .asymptoticallyFlat
      (fun i=>if κ i=0 then .degenerate else .nondegenerate)
    C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B' m L ∧
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B'.ch
    letI (i:I):ChartedSpace Ω (Y i):=B'.ch (some i)
    letI :ChartedSpace E₂ (Ang none):=B'.ch none
    ∃ G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang,
       (∀t y,G.Γ none t y=1 ∧
          G.γ none t y=c30rTod5ActualOuterIntrinsicRoundGram (fun x:Ang none=>x.down) y ∧
          G.Yfield none t y=0 ∧ G.Wfield none t y=0) ∧
       (∀i:I,∀t y,G.Γ (some i) t y=(X i).Γ y ∧ G.γ (some i) t y=(X i).γ y ∧
          G.Yfield (some i) t y=(X i).Y y ∧ G.Wfield (some i) t y=(X i).W y) ∧
       C30RTod5NativeCofinalPhysicalCapsAreInstalled C B' m L D Q₀ G kind k old terminal :=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  intro B' k kind
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B'.ch
  letI (i:I):ChartedSpace Ω (Y i):=B'.ch (some i)
  letI:ChartedSpace E₂ (Ang none):=B'.ch none
  have dom:C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B' m L:=
    c30rTod5_the_fixed_native_log_roster_can_use_its_own_physical_receiving_angles_on_all_the_same_cofinal_cut_domains
      H C B room depth θ covers smooth inv m L z pc
  obtain ⟨G,gAF,gI,pos,write⟩:=
    c30rTod5_the_same_registered_typed_angular_fields_pay_all_original_cap_overlap_inputs_in_their_existing_heterogeneous_rooms
      B' outerSmooth X
  have isAF(i:Idx):kind i=.asymptoticallyFlat↔c30rTod5IsOriginalAFLabel i=true:=by
    cases i with
    | none=>simp [kind,c30rTod5IsOriginalAFLabel]
    | some i=>by_cases Z:κ i=0 <;> simp [kind,Z,c30rTod5IsOriginalAFLabel]
  have kpos(i:Idx):kind i=.nondegenerate→0<k i:=by
    cases i with
    | none=>intro h;cases h
    | some i=>
      intro h
      have nz:κ i≠0:=by intro w;simp [kind,w] at h
      exact lt_of_le_of_ne (kp i) nz.symm
  refine ⟨dom,G,gAF,gI,?_⟩
  exact c30rTod5_the_original_normalized_end_angular_fields_install_their_three_true_physical_caps_on_every_actual_cofinal_double
    C B' m L dom D Q₀ time tS tR future G kind k isAF kpos pos write old terminal
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_matched_original_time_installs_the_very_same_chosen_cap_fields_in_their_actual_receiving_angles_for_every_late_cut
