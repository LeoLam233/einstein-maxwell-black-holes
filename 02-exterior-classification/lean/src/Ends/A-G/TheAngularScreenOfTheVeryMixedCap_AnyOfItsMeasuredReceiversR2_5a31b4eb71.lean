import C30RSeatEndsTheActualMetricOfAnAlreadyInstalledMixedCapPaysBothAngularOverlapJacobiansItsOwnStationaryDerivativeAndTheWholeWrittenScreenOnTheVerySameMeasuredRindlerFootR2
import C30RTod5EitherActuallyMatchedMixedClockOwnsOneIdenticalMarkedPhysicalCapWithItsExactOldFlightAndAllNativeSwitchAngles
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable {M S C Z:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][TopologicalSpace Z]
variable {H:ClassificationInput (M:=M) (S:=S)}{G:Ω×Z→M}{κ:ℝ}
/-- This inverse reading is precisely the one retained by the old four-end cap installer.
The two forms agree on the already chosen cap; no replacement of its angles is needed. -/
theorem the_actual_mixed_cap_read_in_the_already_installed_receiving_angles_has_its_own_intrinsic_screen_equal_to_the_forward_physical_pullback
 [ChartedSpace Ω C][IsManifold PC ∞ C](mark:C≃ₜZ)
 (A:∀k:Z,OriginalCountedPhysicalRindlerPatch H G κ k)(X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
 (θ:C→OpenPartialHomeomorph C Ω)
 (src:∀j:C,(θ j).source=mark ⁻¹' (A (mark j)).near)
 (read:∀j z,(θ j) z=(A (mark j)).θ (mark z))
 (fw:∀j:C,ContMDiffOn PC PC ∞ (θ j) (θ j).source)
 (bw:∀j:C,ContMDiffOn PC PC ∞ (θ j).symm (θ j).target)
 (measured:∀j:C,∀y∈(θ j).source,
    c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) (θ j y)=c30rTod5GenuineMixedLimitingAngularGram (A (mark j)).g (θ j y)):
 ∀k:Z,∀y:C,mark y∈(A k).near→let u:=c30rTod5RindlerOnTheSameOriginalAngle mark (A k).θ
   X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A k).g (u y)).bilinearComp (mfderiv PC PC u y) (mfderiv PC PC u y):=by
 intro k y hy u
 let j:=mark.symm k
 have jm:mark j=k:=mark.apply_symm_apply _
 have sy:y∈(θ j).source:=by rw [src];change mark y∈(A (mark j)).near;rwa [jm]
 have ty:(θ j) y∈(θ j).target:=(θ j).map_source sy
 have rev:(θ j).symm ((θ j) y)=y:=(θ j).left_inv sy
 have idF:(u:C→Ω)=(θ j:C→Ω):=by
   funext z
   change (A k).θ (mark z)=_
   rw [read j z,jm]
 have p:c30rTod5LiteralAngularGramWrittenIn X.γ (θ j) (θ j y)=c30rTod5GenuineMixedLimitingAngularGram (A k).g (θ j y):=(measured j y sy).trans (congrArg (fun k₁:Z=>c30rTod5GenuineMixedLimitingAngularGram (A k₁).g ((θ j) y)) jm)
 have du:=((fw j).contMDiffAt ((θ j).open_source.mem_nhds sy)).mdifferentiableAt (by simp)
 have dv:=((bw j).contMDiffAt ((θ j).open_target.mem_nhds ty)).mdifferentiableAt (by simp)
 have L(v:Ω):mfderiv PC PC (θ j).symm (θ j y) (mfderiv PC PC (θ j) y v)=v:=by
   have h:((θ j).symm ∘ (θ j):C→C)=ᶠ[𝓝 y] id:=((θ j).open_source.eventually_mem sy).mono (fun z hz=>(θ j).left_inv hz)
   have t:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) y dv du v
   rw [h.mfderiv_eq,mfderiv_id] at t
   exact t.symm
 change X.γ y=(c30rTod5GenuineMixedLimitingAngularGram (A k).g ((u:C→Ω) y)).bilinearComp (mfderiv PC PC (u:C→Ω) y) (mfderiv PC PC (u:C→Ω) y)
 rw [idF,←p]
 apply ContinuousLinearMap.ext;intro v;apply ContinuousLinearMap.ext;intro w
 change X.γ y v w=X.γ ((θ j).symm (θ j y)) (mfderiv PC PC (θ j).symm (θ j y) (mfderiv PC PC (θ j) y v)) (mfderiv PC PC (θ j).symm (θ j y) (mfderiv PC PC (θ j) y w))
 rw [rev]
 exact (congrArg₂ (fun (z₁ z₂:Ω)=>X.γ y z₁ z₂) (L v) (L w)).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_mixed_cap_read_in_the_already_installed_receiving_angles_has_its_own_intrinsic_screen_equal_to_the_forward_physical_pullback
