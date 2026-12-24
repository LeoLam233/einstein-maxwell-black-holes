import C30RTod5TheActualMatchedRimPacketsGiveTheWholeCofinalFillingAtlasTogetherWithTheExactPhysicalCappingAndSwitchScales

namespace EMClassification.Tod4
open Set Function Filter Topology
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {Q:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
  {I:Type*}{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Ix" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "V" => (C30RTod5SharpRimVectorModel (I:=I))

/-- Only the local displayed angular charts are changed. Each charted
space, original orbit collar, threshold and both smooth product maps
are literally the earlier same delivered ones. -/
def C30RTod5ActualSharpFillingRimAtlas.withItsOwnGenuineReceivingAngles
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (θ:∀i:Ix,Ang i→OpenPartialHomeomorph (Ang i) Ω)
    (covers:∀i y,y∈(θ i y).source)
    (smooth:letI:=B.ch;∀i y,ContMDiffOn 𝓘(ℝ,V i) 𝓘(ℝ,Ω) ∞ (θ i y) (θ i y).source)
    (inv:letI:=B.ch;∀i y,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,V i) ∞ (θ i y).symm (θ i y).target):
    C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y :=
  {B with angle:=θ,angleCover:=covers,angleSmooth:=smooth,angleInvSmooth:=inv}

variable [T2Space Q][SecondCountableTopology Q][IsManifold CutModel ∞ Q][PreconnectedSpace Q]
  [Finite I][∀i,CompactSpace (Y i)]

/-- This writes the same actual physical radius gaps, exact terminal
half rooms, original compatible core and cofinal unchanged regions,
with the receiving angles that already read their own physics. The
literal zero-time/orbit chart is not chosen again. -/
theorem c30rTod5_the_fixed_native_log_roster_can_use_its_own_physical_receiving_angles_on_all_the_same_cofinal_cut_domains
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S))
    (C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) Ix)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=OrbitSpace H.flow H.outside) Y)
    (room:letI:=H.actualOrbitChartedSpace;∀i,(C.room i:Set (OrbitSpace H.flow H.outside))=(B.log i).source)
    (depth:letI:=H.actualOrbitChartedSpace;∀i,C.depth i=fun q=>(B.log i q).1)
    (θ:∀i:Ix,Ang i→OpenPartialHomeomorph (Ang i) Ω)
    (covers:∀i y,y∈(θ i y).source)
    (smooth:letI:=H.actualOrbitChartedSpace;letI:=B.ch;∀i y,ContMDiffOn 𝓘(ℝ,V i) 𝓘(ℝ,Ω) ∞ (θ i y) (θ i y).source)
    (inv:letI:=H.actualOrbitChartedSpace;letI:=B.ch;∀i y,ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,V i) ∞ (θ i y).symm (θ i y).target)
    (m:Ix→ℝ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)(z:Ang none)
    (pc:IsPreconnected (univ:Set (OrbitSpace H.flow H.outside))):
    letI:=H.actualOrbitChartedSpace
    let B':=B.withItsOwnGenuineReceivingAngles θ covers smooth inv
    C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B' m L :=by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  letI:T2Space (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitT2
  letI:SecondCountableTopology (OrbitSpace H.flow H.outside):=H.actualOutsideOrbitSecondCountable
  letI:PreconnectedSpace (OrbitSpace H.flow H.outside):=⟨pc⟩
  letI:Fintype Ix:=Fintype.ofFinite Ix
  intro B'
  letI:=B'.ch
  exact c30rTod5_one_genuine_cofinal_sequence_has_its_actual_full_signed_gap_and_exact_prescribed_physical_ratios
    C B'.log B'.base m B'.target room depth c30rTod5IsOriginalAFLabel B'.angle
    (fun i y=>⟨y,B'.angleCover i y⟩) B'.logSmooth B'.invSmooth B'.angleSmooth B'.angleInvSmooth
    L none z

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_native_log_roster_can_use_its_own_physical_receiving_angles_on_all_the_same_cofinal_cut_domains
