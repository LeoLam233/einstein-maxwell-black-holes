import C30RSeatEndsTheSameOriginalCountedZeroGravityExponentialHasItsRealNormalizedDensityRadialEndModelOnEveryTimeRadiusAndAngularTangentPairR2
import C30RTod5TheDensityCorrectedClockDerivativeReadsTheActualGaussianBasisAndTheSameScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Function Matrix WedgeEdge C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => (ℝ×ℝ)
local notation "P" => actualNHSpacetimePhase E
local notation "PC" => 𝓘(ℝ,E)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- It is the already selected true Gaussian limit of the same original
g/F and the same normalized Γ that has positive time-zero radial and
angular block. No further model or square root is selected. -/
theorem c30rTod5_the_same_genuine_charged_density_radius_model_pays_the_exact_diagonal_four_metric_in_its_actual_temporal_frame
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][ChartedSpace E C][IsManifold PC ∞ C]
    {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
    (Γ:C→ℝ)(normalized:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)
    (i:C)(v x σ:ℝ)(xp:0<x)(σ₂:σ^2=1)(y:E)
    (hy:y∈Metric.ball (chartAt E i i) (A i).d)
    (diff:DifferentiableAt ℝ (Γ ∘ (chartAt E i).symm) y)(u w:P) :
    let a:=(A i).A
    let g:=Γ ∘ (chartAt E i).symm
    let γ:=originalChargedAngularGram a (chargedGaussianAngleInjection y)
    let W:=chargedNativePhysicalDriftVector a g y
    let J:=c30rTod5ReadActualNativeGaussianPhase.comp (c30rTod5ActualDensityClockGaussianFrame (g y) x σ (fderiv ℝ g y) W)
    let z:=originalChargedNativePhaseVector (v,(g y)*x,y)
    chartB a.metric z (J u) (J w)=(g y)*(-u.1*w.1+u.2.1*w.2.1)+γ u.2.2 w.2.2 := by
  intro a g γ W J z
  let p:P:=(v,x,y)
  let f:=originalChargedNativeGammaRadius g
  let d:=fderiv ℝ g y
  let L:=c30rTod5ActualDensityClockGaussianFrame (g y) x σ d W
  let b (t:P):ℝ:=σ*t.1+t.2.1
  let θ (t:P):E:=t.2.2-(b t) • W
  let U (t:P):P:=(b t/x,x*t.2.1,θ t)
  have dr(t:P):fderiv ℝ f p (U t)=L t:=by
    rw [the_physical_frechet_derivative_of_the_same_density_radius_replacement_has_its_actual_angular_shear g p diff,
      c30rTod5_the_actual_scaled_density_frame_reads_its_true_three_gaussian_columns]
    change (b t/x,(g y)*(x*t.2.1)+x*d (θ t),θ t) =
      (b t/x,(g y)*x*t.2.1+x*d (θ t),θ t)
    rw [mul_assoc]
  have hv(t:P):originalChargedNativePhaseVector t=c30rTod5ReadActualNativeGaussianPhase t:=by
    change originalChargedNativePhaseVector t=c30rTod5GaussianNativeClockFrame 0 1 1 t
    rw [c30rTod5_the_same_gaussian_power_clock_frame_writes_the_original_columns]
    simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,c30rTod5GaussianSpatialTemporalColumns,add_assoc]
  have H:=normalized i p hy (U u) (U w)
  change chartB a.metric z (originalChargedNativePhaseVector (fderiv ℝ f p (U u)))
      (originalChargedNativePhaseVector (fderiv ℝ f p (U w)))=
      actualNHSameOneNormalizedModel γ (g y) x W (U u) (U w) at H
  rw [dr,dr,hv,hv] at H
  change chartB a.metric z (J u) (J w)=actualNHSameOneNormalizedModel γ (g y) x W (U u) (U w) at H
  rw [H]
  have wread(t:P):(U t).2.2+(x*(U t).1) • W=t.2.2:=by
    change t.2.2-(b t) • W+(x*(b t/x)) • W=t.2.2
    rw [show x*(b t/x)=b t by field_simp [xp.ne'],sub_add_cancel]
  have norm:(U u).1*(U w).2.1+(U w).1*(U u).2.1-x^2*(U u).1*(U w).1=
      -u.1*w.1+u.2.1*w.2.1:=by
    calc
      _=b u*w.2.1+b w*u.2.1-b u*b w:=by
        dsimp only [U,Prod.fst,Prod.snd]
        field_simp [xp.ne'] <;> ring
      _=-(σ^2)*u.1*w.1+u.2.1*w.2.1:=by dsimp only [b];ring
      _=_:=by rw [σ₂];ring
  simp only [actualNHSameOneNormalizedModel,wread,norm]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_genuine_charged_density_radius_model_pays_the_exact_diagonal_four_metric_in_its_actual_temporal_frame
