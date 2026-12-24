import C30RTod5TheBarePhysicallySolvedOldGraphBookChoosesItsSameIntrinsicCapFieldsAndTheirNativeAngularCancellationOnEveryActualLateFillR6
import C30RTod5TheTrueHarmonicOuterAngleCarriesItsLiteralRoundBilinearMetricAndTheExactlyOrthogonalCartesianRadialLegR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {Q I:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q]
  {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
  [Fact (Module.finrank ℝ SpaceModel=2+1)]
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "V" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₀" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 2))

set_option maxHeartbeats 0 in
/-- The same recorded round cap and the actual assigned angular
atlas give the literal polar Cartesian Gram. There is no choice
of a second screen for the rounded outer double. -/
theorem c30rTod5_the_original_outer_seed_supplies_its_true_polar_split_in_each_registered_angle_of_its_same_harmonic_chart
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y):
    letI:∀j:Option I,ChartedSpace (V j) (Ang j):=B.ch
    letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
    ∀(P:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels («V»:=V) Ang)
      (F:Ang none≃ₜActualEndUnitSphere),
      ContMDiff I₀ (𝓡 2) ∞ (F:Ang none→ActualEndUnitSphere)→
      ContMDiff (𝓡 2) I₀ ∞ (F.symm:ActualEndUnitSphere→Ang none)→
      (∀s y,P.γ none s y=c30rTod5ActualOuterIntrinsicRoundGram F y)→
      ∀j:Ang none,
        let n:=fun β:Ω=>(F ((B.angle none j).symm β)).val
        ∀β∈(B.angle none j).target,DifferentiableAt ℝ n β ∧
        ∀ r:ℝ,∀a d:ℝ×Ω,
          let E:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
          inner ℝ (E a) (E d)=a.1*d.1+r^2*P.capScreen B.angle ⟨none,j⟩ (1,β) a.2 d.2:=by
  letI:∀j:Option I,ChartedSpace (V j) (Ang j):=B.ch
  letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
  intro P F fs fi G j n β hb
  let e:=B.angle none j
  have es:ContMDiffOn I₀ I₂ ∞ e e.source:=B.angleSmooth none j
  have ei:ContMDiffOn I₂ I₀ ∞ e.symm e.target:=B.angleInvSmooth none j
  have u:ContMDiff (𝓡 2) (𝓘(ℝ,SpaceModel)) ∞ (Subtype.val:ActualEndUnitSphere→SpaceModel):=contMDiff_coe_sphere
  have nc:ContDiffOn ℝ ∞ n e.target:=contMDiffOn_iff_contDiffOn.mp ((u.comp fs).comp_contMDiffOn ei)
  have read:=(c30rTod5_the_native_round_outer_screen_is_smooth_strictly_positive_and_is_the_same_cartesian_radial_split F fs fi e es ei).2 β hb
  refine ⟨(nc.contDiffAt (e.open_target.mem_nhds hb)).differentiableAt (by simp),?_⟩
  intro r a d
  have D:=read.2.2.2.2 r a d
  have E:P.capScreen B.angle ⟨none,j⟩ (1,β) a.2 d.2=
      inner ℝ (fderiv ℝ n β a.2) (fderiv ℝ n β d.2):=by
    change P.γ none 1 (e.symm β) (mfderiv I₂ I₀ e.symm β a.2) (mfderiv I₂ I₀ e.symm β d.2)=_
    rw [G]
    exact read.2.2.2.1 a.2 d.2
  rw [E]
  exact D

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_outer_seed_supplies_its_true_polar_split_in_each_registered_angle_of_its_same_harmonic_chart
