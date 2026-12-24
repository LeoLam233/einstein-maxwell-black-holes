import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_LINEAR_PHYSICAL_CURRENT
import TOD4_GRAPH_ACTUAL_LAPSE_STRICT_MAXIMUM_SOURCE_R4

/-! Genuine coordinate covariance of the induced scalar
Laplacian, including a nonlinear normal-coordinate change.
The raised gradient and density are transported first, then
the true Piola identity reads the same scalar. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphNativeWrittenGradient (h : SpatialCov2) (f : SpaceModel→ℝ)
    (x : SpaceModel) : Tangent :=
  ((h x)⁻¹).mulVec (fun i=>normCutSpatialPartial f x i)

def actualGraphNativeWrittenLaplacian (h : SpatialCov2) (f : SpaceModel→ℝ)
    (x : SpaceModel) : ℝ :=
  actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent h
    (actualGraphNativeWrittenGradient h f)) x/actualHorizontalChartDensity h x

theorem actualGraph_same_native_raised_gradient_under_true_rechart
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (f : SpaceModel→ℝ) (x : SpaceModel)
    (F₁ : DifferentiableAt ℝ F x) (D : DifferentiableAt ℝ f (F x))
    (J0 : (actualSpatialJacobian F x).det≠0) (H0 : (h (F x)).det≠0) :
    actualGraphNativeWrittenGradient (actualNativeSpatialMetricPull h F) (f∘F) x=
      actualNativeSpatialVectorPull F (actualGraphNativeWrittenGradient h f) x := by
  let J := actualSpatialJacobian F x
  let g := h (F x)
  let h' := J.transpose*g*J
  have JI : IsUnit J.det := isUnit_iff_ne_zero.mpr J0
  have Hg : IsUnit g.det := isUnit_iff_ne_zero.mpr H0
  have H' : IsUnit h'.det := by
    unfold h'
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (JI.mul Hg).mul JI
  let a : Tangent := fun i=>normCutSpatialPartial (f∘F) x i
  let b : Tangent := fun i=>normCutSpatialPartial f (F x) i
  have r : a=J.transpose.mulVec b := by
    funext i
    exact actual_spatial_chart_directional_chain F f x F₁ D i
  show h'⁻¹.mulVec a=J⁻¹.mulVec (g⁻¹.mulVec b)
  have t := actualFilling_inverse_metric_gradient_vector_transport g h' J JI Hg H' rfl b a r (1:ℝ)
  simpa only [one_smul] using t

set_option maxHeartbeats 1950000 in
theorem actualGraph_same_native_laplacian_under_true_rechart
    (h : SpatialCov2) (F : SpaceModel→SpaceModel) (f : SpaceModel→ℝ) (x : SpaceModel)
    (F₂ : ContDiffAt ℝ 2 F x)
    (H : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ f (F y) ∧
      (actualSpatialJacobian F y).det≠0 ∧ 0<(h (F y)).det)
    (ud : ∀ i,DifferentiableAt ℝ (fun y=>actualNativeSpatialVolumeCurrent h
      (actualGraphNativeWrittenGradient h f) y i) (F x)) :
    actualGraphNativeWrittenLaplacian (actualNativeSpatialMetricPull h F) (f∘F) x=
      actualGraphNativeWrittenLaplacian h f (F x) := by
  let G := actualNativeSpatialMetricPull h F
  let V := actualGraphNativeWrittenGradient h f
  have Vg : actualGraphNativeWrittenGradient G (f∘F)=ᶠ[𝓝 x] actualNativeSpatialVectorPull F V :=
    H.mono (fun y Y=>actualGraph_same_native_raised_gradient_under_true_rechart h F f y
      Y.1 Y.2.1 Y.2.2.1 Y.2.2.2.ne')
  have C := actual_native_physical_density_Divergence_rechart h F V x F₂ H.self_of_nhds.2.2.1
    (H.mono fun _ Y=>Y.2.2.2.le) ud
  have J :
      actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent G
        (actualGraphNativeWrittenGradient G (f∘F))) x=
        actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent G (actualNativeSpatialVectorPull F V)) x := by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have g :
        (fun y=>actualNativeSpatialVolumeCurrent G (actualGraphNativeWrittenGradient G (f∘F)) y i)=ᶠ[𝓝 x]
        (fun y=>actualNativeSpatialVolumeCurrent G (actualNativeSpatialVectorPull F V) y i) :=
      Vg.mono (fun y Y=>by simp only [actualNativeSpatialVolumeCurrent,Y])
    have e : fderiv ℝ (fun y=>actualNativeSpatialVolumeCurrent G
        (actualGraphNativeWrittenGradient G (f∘F)) y i) x=
      fderiv ℝ (fun y=>actualNativeSpatialVolumeCurrent G (actualNativeSpatialVectorPull F V) y i) x := g.fderiv_eq
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) e
  have volume := actual_native_spatial_same_volume_density h F x H.self_of_nhds.2.2.2.le
  have det : (fderiv ℝ F x).det≠0 := by
    intro h0
    exact H.self_of_nhds.2.2.1 ((actual_spatial_transfer_det (fderiv ℝ F x)).trans h0)
  unfold actualGraphNativeWrittenLaplacian
  rw [J,C,volume]
  exact mul_div_mul_left _ _ (abs_pos.mpr det).ne'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_native_raised_gradient_under_true_rechart
#print axioms EMClassification.Tod4.actualGraph_same_native_laplacian_under_true_rechart
