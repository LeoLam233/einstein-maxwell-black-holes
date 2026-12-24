import C30RTod5TheTrueOriginalHarmonicLogHeadPaysThePhysicalVelocityOfEveryClosedOuterShoulderForAllPositiveParameters
import C30RTod5EachRealClosedPhysicalShoulderHasItsOwnStationarySourceAndItsTrueEndAngularReceivingChartR6

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S] {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}[Fintype (Option I)]{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Idx" => Option I
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Ω" => (ℝ×ℝ)
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "Iₙ" => 𝓘(ℝ,V)

set_option maxHeartbeats 0 in
/-- One head in the original harmonic far orbit controls both pages
of every later cofinal filling, in every genuine receiving angle.
There is no bound on the travel time across the installed cap. -/
theorem c30rTod5_on_the_same_actual_outer_log_head_every_closed_af_shoulder_pays_the_real_installed_velocity_in_its_own_verified_receiving_angle
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (δ:ℝ)(dp:0<δ)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B₀:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B₀)(Bpos:0<B₀)
    (reader:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (src:letI:=H.actualOrbitChartedSpace;(B.log none).source=eAF.source)
    (angle:letI:=H.actualOrbitChartedSpace;∀q,(B.log none) q=((eAF q).1,ULift.up (eAF q).2)):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    letI := B.ch
    letI:ChartedSpace V (Ang none):=B.ch none
    let F:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
    ContMDiff Iₙ (𝓡 2) ∞ F → ContMDiff (𝓡 2) Iₙ ∞ F.symm →
    ∃ R₀:ℝ,∀h, R₀<Real.exp h→
      (∀ q∈(B.log none).source,h≤(B.log none q).1 →
        let c:ℝ→M:=fun t=>(N.product (t,q)).val
        H.g (c 0) (velocity c 0) (velocity c 0)<0) ∧
      ∀ (c:Idx→ℝ)(p:Idx→OpenPartialHomeomorph ℝ ℝ)(φ:Idx→ℝ→ℝ)
        (X:C30RTod5SamePhysicalCutRadius B.log c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
        (A:ActualFillingOriginalInteriorAndTerminalCharts
          (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q)) Q (Sigma (C30RTod5SharpRimAngle Y)) Ω)
        (R:C30RTod5ActualSameTruncationShellRoster A L Idx){S₀:Set ℝ}
        (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
        (P:C30RTod5OriginalAngularCapSeed R S₀)(s:ℝ)(hs:s∈S₀)(band:s∈Icc δ (1:ℝ)),
        (∀ j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart B.log p B.angle j).source)→
        (∀ j x,x∈(A.terminal j).source→((A.terminal j x).1.val,(A.terminal j x).2)=c30rTod5PhysicalRimChart B.log p B.angle j x.val)→
        (∀ j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
        ∀g:ℝ,0<g→(∀s,p none s=g*(Real.exp (c none)-Real.exp s))→
        R.lo none=g*c30rTod5OriginalRatioScale true (c none)→
        R.hi none=g*(2*c30rTod5OriginalRatioScale true (c none))→
        R.label=Sigma.fst→
        P.kind none=.asymptoticallyFlat→P.timeUnits none=N.a→P.gapUnits none=g→
        P.scale none=c30rTod5OriginalRatioScale true (c none)→
        (∀ (j:Ang none) (β:Ω),
          let dθ:Ω→L[ℝ]V:=mfderiv I₂ Iₙ ((B.angle none j).symm:Ω→Ang none) β
          let γ:V→L[ℝ]V→L[ℝ]ℝ:=c30rTod5ActualOuterIntrinsicRoundGram
            (F:Ang none→ActualEndUnitSphere) ((B.angle none j).symm β)
          P.γ ⟨none,j⟩ (s,β)=γ.bilinearComp dθ dθ)→
        (∀ (j:Ang none) β,P.Y ⟨none,j⟩ (s,β)=0 ∧ P.W ⟨none,j⟩ (s,β)=0)→
        R.side none=Subtype.val ⁻¹' (B.log none).source →
        ∀ (old:Bool×Q)(terminal:(Sigma (C30RTod5SharpRimAngle Y)))
          (x:ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut B.log c→Q))),
        x.val.2∈R.side none →
        R.lo none≤X.radius x.val.2.val →
        X.radius x.val.2.val≤R.hi none →
        h≤(B.log none x.val.2.val).1 →
        ∃j:Ang none,(B.log none x.val.2.val).2∈(B.angle none j).source ∧
          let C:=A.closedWrittenDoubleCover.repackNative L
          let y:=C.chart (.inr ⟨none,j⟩) x
          let U:=actualAxisRepack.symm (1,L (0,-P.producesIntrinsicCaps.drift ⟨none,j⟩ (s,y)))
          actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor s (.inr ⟨none,j⟩) y) U U<0:=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:=B.ch
  letI:ChartedSpace V (Ang none):=B.ch none
  intro F forward backward
  obtain ⟨ρ,integrate⟩:=
    c30rTod5_one_true_original_harmonic_log_head_pays_every_actual_closed_shoulder_in_the_whole_positive_sharp_filling_band
      N Qe unit qa qb qψ δ dp k eAF B₀ AF Bpos reader B src angle forward backward
  refine ⟨ρ,?_⟩
  intro h far
  obtain ⟨original,physical⟩:=integrate h far
  refine ⟨original,?_⟩
  intro c p φ X L A R T W P s hs ss dom read install g gp shape lo hi labels kind time gap scale gram shift side old terminal x xs h₁ h₂ hx
  obtain ⟨j,u,ju,js⟩:=
    c30rTod5_the_same_real_closed_shoulder_has_its_actual_stationary_source_and_its_unchanged_receiving_angle
      R B.log p B.angle labels dom none x xs h₁ h₂
  exact ⟨j,js,physical c p φ X L A R W P s hs ss dom read install g gp shape lo hi labels kind time gap scale gram shift
      old terminal u j x ju h₁ h₂ hx⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_on_the_same_actual_outer_log_head_every_closed_af_shoulder_pays_the_real_installed_velocity_in_its_own_verified_receiving_angle
