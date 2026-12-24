import C30RTod6TheOriginalRegisteredVanishingSectionPossessesItsActualWholeSmoothSignedGeometriesOnEveryPositiveGravityEndInTheSameCountedBookR2
import C30RSeatSpin.OriginalPhysicalOneActualPositiveFiniteEndOfTheUncutGraphNowSuppliesItsWholeCofinalRegularCollarR2

/-! Keep the actually selected local signed rooms of the original uncut
section while producing its whole regular collar. The common material
time hand is the one already attached to the original physical count,
not an additional choice of a direction or an unrelated exterior graph. -/
namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open EMClassification.C30RSeatEnds
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 [TopologicalSpace Y][CompactSpace Y][Nonempty Y]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

theorem c30rTod2_the_actual_already_registered_positive_end_draws_its_whole_reflecting_collar_without_losing_any_of_its_original_local_readers
    {I:Type*}(C:ActualGraphNativeLogClockCollars Q I)(i:I)
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (ch:ChartedSpace Ω Y)(e e₀:OpenPartialHomeomorph Q (ℝ×Y))(same:e=e₀)
    (P act:StationaryFlow Y)(ac:Continuous (fun z:ℝ×Y=>P.eval z.1 z.2))
    (eRoom:(C.room i:Set Q)=e.source)(eDepth:C.depth i=fun q=>(e q).1)
    (κ sign lo:ℝ)(targets:∀a>lo,∀y:Y,(a,y)∈e.target)
    (w:Q→ℝ)(gap:∀p∈H.outside,c30rOriginalF H p<1)
    (native:C30RTod6PositiveUncutSectionHasTheActualProductsOfItsOwnTimeHand
      H N Qe ch e e₀ P act sign κ lo w):
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    letI : ChartedSpace Ω Y := ch
    ContMDiff CutModel RModel ∞ w →
    (∀q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H w q)) →
    ∃ B:ℝ,0≤B ∧ sign^2=1 ∧
      C30RTod2ActualFinalPositiveFiniteCollarOnItsOwnOriginalLogBook e P w κ sign B ∧
      ∀y:Y,∃(k:OpenPartialHomeomorph Y Ω)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(O:Opens E)(μ ν:ℝ),
        y∈k.source ∧ ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ k.symm k.target ∧
        c30rTod6NativeFiniteClockPhase act sign sign=P ∧ 0<μ ∧ 0<ν ∧ μ*ν=1 ∧
        C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k P X g g₁ O κ μ ν sign lo (k y) ∧
        C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k P X g κ μ ν sign (k y) w B:=by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  letI : ChartedSpace Ω Y := ch
  intro ws law
  obtain ⟨b,B,Bp,height,physical⟩:=native
  have height₀(q:Q)(he:q∈e.source)(hq:b≤(e q).1):|w q|≤B:=by
    rw [same] at he hq
    exact height q he hq
  have localAll(y:Y):∃(k:OpenPartialHomeomorph Y Ω)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(O:Opens E)(μ ν:ℝ),
      y∈k.source ∧ ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ k.symm k.target ∧
      c30rTod6NativeFiniteClockPhase act sign sign=P ∧ sign^2=1 ∧ 0<μ ∧ 0<ν ∧ μ*ν=1 ∧
      C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k P X g g₁ O κ μ ν sign lo (k y) ∧
      C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k P X g κ μ ν sign (k y) w B:=by
    obtain ⟨k,X,g,g₁,O,sg,μ,ν,ks,km,eq,phase,sg₂,mp,np,mn,sector,limit⟩:=physical y
    subst sg
    exact ⟨k,X,g,g₁,O,μ,ν,ks,km,phase,sg₂,mp,np,mn,sector,limit⟩
  have sq:sign^2=1:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,proof,_⟩:=localAll (Classical.choice (inferInstance:Nonempty Y))
    exact proof
  have room(y:Y):∃(k:OpenPartialHomeomorph Y Ω)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(O:Opens E)(μ ν:ℝ),
      y∈k.source ∧ C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k P X g g₁ O κ μ ν sign lo (k y) ∧
        C30RTod6TheTrueUnscaledSignedLimitHasAnEntireRegularInvertibleMeridianProduct Qe N e k P X g κ μ ν sign (k y) w B:=by
    obtain ⟨k,X,g,g₁,O,μ,ν,ks,_,_,_,_,_,_,sector,limit⟩:=localAll y
    exact ⟨k,X,g,g₁,O,μ,ν,ks,sector,limit⟩
  refine ⟨B,Bp,sq,
    c30rTod2_one_actual_positive_finite_end_of_the_original_uncut_solution_builds_its_own_whole_bounded_material_roof_and_true_cofinal_reflecting_collar
      C i N Qe e P ac eRoom eDepth w gap κ sign lo b B Bp sq targets height₀ room ws law,?_⟩
  intro y
  obtain ⟨k,X,g,g₁,O,μ,ν,ks,km,phase,_,mp,np,mn,sector,limit⟩:=localAll y
  exact ⟨k,X,g,g₁,O,μ,ν,ks,km,phase,mp,np,mn,sector,limit⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_actual_already_registered_positive_end_draws_its_whole_reflecting_collar_without_losing_any_of_its_original_local_readers
