import C30RTod5TheFixedExtremeCapUsesTheOriginalNormalizedDensityBothTrueDriftsAndTheSameChargedHorizonMetricR2
import C30RSeatEndsAllOriginalChargedHorizonAngularGramsReadOneGenuineIntrinsicTangentMetricOnTheirOwnTrueGaussianScreen

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- Reading the fixed intrinsic cap Gram in its actual receiving
coordinates gives the identical Gaussian screen, not just an
isometric copy. Its signed radial-angular drift is the exact
physical W leg of the same positive density. -/
theorem c30rTod5_the_same_fixed_extreme_cap_angular_screen_and_radial_drift_are_the_native_gaussian_coefficients_on_their_own_receiving_room
    {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
    (Γ:C→ℝ)(W:(x:C)→TangentSpace PC x)(σ:ℝ)(X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (xΓ:X.Γ=Γ)(xγ:X.γ=actualOriginalChargedTangentGramCLM A)(xW:∀y,X.W y=σ • W y)
    (drift:∀i y:C,y∈(chartAt Ω i).source→(chartAt Ω i) y∈ball ((chartAt Ω i) i) (A i).d→
      mfderiv PC PC (chartAt Ω i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Ω i).symm) ((chartAt Ω i) y))
    (i:C)(β:Ω)(hb:β∈ball ((chartAt Ω i) i) (A i).d):
    let e:=chartAt Ω i
    let y:=e.symm β
    X.Γ y=Γ y ∧
    c30rTod5LiteralAngularGramWrittenIn X.γ e β=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection β) ∧
    (mfderiv PC PC e y (X.W y):Ω)=σ • chargedNativePhysicalDriftVector (A i).A (Γ ∘ e.symm) β:=by
  intro e y
  have target:β∈e.target:=(A i).sub ((A i).ball (ball_subset_closedBall hb))
  have source:y∈e.source:=e.map_target target
  have back:e y=β:=e.right_inv target
  have own:e y∈ball (e i) (A i).d:=back.symm ▸ hb
  refine ⟨congrFun xΓ y,?_,?_⟩
  · have es:MDifferentiableAt PC PC e y:=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)).contMDiffAt
      (e.open_source.mem_nhds source)).mdifferentiableAt (by simp)
    have bs:MDifferentiableAt PC PC e.symm β:=((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)).contMDiffAt
      (e.open_target.mem_nhds target)).mdifferentiableAt (by simp)
    let f:Ω→L[ℝ]Ω:=mfderiv PC PC e y
    let q:Ω→L[ℝ]Ω:=mfderiv PC PC e.symm β
    have Id:(e∘e.symm:Ω→Ω)=ᶠ[𝓝 β] id:=(e.open_target.eventually_mem target).mono (fun a A=>e.right_inv A)
    have inverse(u:Ω):f (q u)=u:=by
      have d:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) β es bs u
      have de:=congrArg (fun L:Ω→L[ℝ]Ω=>L u) (Id.mfderiv_eq (I:=PC) (I':=PC))
      exact d.symm.trans (de.trans (by rw [mfderiv_id];rfl))
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [xγ]
    change actualOriginalChargedTangentGram A y (q u) (q v)=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection β) u v
    have exactGram:=every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative
      A i y source own (q u) (q v)
    change actualOriginalChargedTangentGram A y (q u) (q v)=
      originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (e y)) (f (q u)) (f (q v)) at exactGram
    simpa only [back,inverse] using exactGram
  · rw [xW,map_smul]
    exact congrArg (fun v:Ω=>σ • v) ((drift i y source own).trans
      (congrArg (chargedNativePhysicalDriftVector (A i).A (Γ ∘ e.symm)) back))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_fixed_extreme_cap_angular_screen_and_radial_drift_are_the_native_gaussian_coefficients_on_their_own_receiving_room
