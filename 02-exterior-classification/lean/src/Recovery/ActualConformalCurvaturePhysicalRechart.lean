import integration_tod3.SpinActualSpatialChartScalar
import integration_tod3.SpinActualNativeOpenParallelFlatness
import integration_tod3.RecoveryActualConformalFlux

/-! The full Riemann-zero assertion survives any actual spatial
rechart; the original scalar u is pulled together with its metric.
This closes the gap between the finite observing windows and any
chart later used to recover the original model. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

theorem actual_recovery_conformal_metric_commutes_with_same_chart_pull
    (h : SpatialCov2) (u : SpaceModel→ℝ) (f : SpaceModel→SpaceModel) (x : SpaceModel) :
    actualRecoveryMetric (actualCoordinatePull f h) (u ∘ f) x=
      actualCoordinatePull f (actualRecoveryMetric h u) x := by
  unfold actualRecoveryMetric actualRecoveryLapse nativeSpinConformalMetric actualCoordinatePull
  change (Real.exp (u (f x)))^2 • ((actualChartJacobian f x).transpose*h (f x)*actualChartJacobian f x)=
    (actualChartJacobian f x).transpose*((Real.exp (u (f x)))^2 • h (f x))*actualChartJacobian f x
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem actual_native_written_full_curvature_zero_pulls_through_genuine_rechart
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (V Ω : Set SpaceModel)
    (Vo : IsOpen V) (Ωo : IsOpen Ω)
    (fs : ContDiffOn ℝ ∞ f V) (m : MapsTo f V Ω)
    (J₀ : ∀ y∈V,IsUnit (actualChartJacobian f y).det)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (sy : ∀ y∈Ω,(g y).transpose=g y)
    (po : ∀ y∈Ω,∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (g y) w)
    (x : SpaceModel) (hx : x∈V)
    (flat : ∀ i j,actualNativeOriginalRiemannMatrix g i j (f x)=0) (i j : Ix3) :
    actualNativeOriginalRiemannMatrix (actualCoordinatePull f g) i j x=0 := by
  let G := actualCoordinatePull f g
  let J := actualChartJacobian f
  have s (y : SpaceModel) (hy : y∈V) : (G y).transpose=G y := by
    unfold G actualCoordinatePull
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sy _ (m hy),mul_assoc]
  have p (y : SpaceModel) (hy : y∈V) : ∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (G y) w :=
    actual_spatial_metric_pull_positive (g (f y)) (J y) (J₀ y hy) (po _ (m hy))
  have Js := actual_chartJacobian_smoothOn f V Vo fs
  have Gs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>G y i j) V :=
    actual_spatial_matrix_mul_smoothOn _ J V
      (actual_spatial_matrix_mul_smoothOn (fun y=>(J y).transpose) (fun y=>g (f y)) V
        (fun i j=>Js j i) (fun i j=>(hs i j).comp fs m)) Js i j
  have rs (a b : Ix3) :
      actualCurvatureSlots g (f x) a b=actualNativeOriginalRiemannMatrix g a b (f x) :=
    actual_spatial_curvature_slots_are_original Ω Ωo g (f x) (m hx) hs
      (fun y hy a b=>congrFun (congrFun (sy y hy) b) a) po a b
  have rG : actualCurvatureSlots G x i j=actualNativeOriginalRiemannMatrix G i j x :=
    actual_spatial_curvature_slots_are_original V Vo G x hx Gs
      (fun y hy a b=>congrFun (congrFun (s y hy) b) a) p i j
  have det (y : SpaceModel) (hy : y∈Ω) : IsUnit (g y).det :=
    actual_native_spin_h_det_unit (g y) (fun a b=>congrFun (congrFun (sy y hy) b) a) (po y hy)
  have R := actual_coordinate_curvature_pull g f V Ω Vo Ωo fs m J₀ hs sy det x hx i j
  have src : actualCurvatureSlots g (f x)=(fun _ _=>(0 : Mat)) :=
    funext (fun a=>funext (fun b=>(rs a b).trans (flat a b)))
  rw [rG,src] at R
  simpa [pulledCurvatureSlots] using R

theorem actual_recovery_same_conformal_flatness_receipt_through_overlap
    (h g : SpatialCov2) (u v : SpaceModel→ℝ) (f : SpaceModel→SpaceModel)
    (V Ω : Set SpaceModel) (Vo : IsOpen V) (Ωo : IsOpen Ω)
    (fs : ContDiffOn ℝ ∞ f V) (m : MapsTo f V Ω)
    (J₀ : ∀ y∈V,IsUnit (actualChartJacobian f y).det)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω) (vS : ContDiffOn ℝ ∞ v Ω)
    (sy : ∀ y∈Ω,∀ i j,g y i j=g y j i)
    (po : ∀ y∈Ω,∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (g y) w)
    (x : SpaceModel) (hx : x∈V)
    (met : h=ᶠ[𝓝 x]actualCoordinatePull f g) (sc : u=ᶠ[𝓝 x](v ∘ f))
    (flat : ∀ i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric g v) i j (f x)=0) (i j : Ix3) :
    actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j x=0 := by
  let G := actualRecoveryMetric g v
  have E : actualRecoveryMetric h u=ᶠ[𝓝 x]actualCoordinatePull f G := by
    filter_upwards [met,sc] with y hy hu
    change h y=actualCoordinatePull f g y at hy
    change u y=(v ∘ f) y at hu
    have D : actualRecoveryMetric h u y=actualRecoveryMetric (actualCoordinatePull f g) (v ∘ f) y := by
      unfold actualRecoveryMetric actualRecoveryLapse nativeSpinConformalMetric
      change (Real.exp (u y))^2 • h y=(Real.exp ((v ∘ f) y))^2 • actualCoordinatePull f g y
      rw [hy,hu]
    exact D.trans (actual_recovery_conformal_metric_commutes_with_same_chart_pull g v f y)
  rw [actual_native_riemann_matrix_same_metric_germ E i j]
  have H (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>G y i j) Ω :=
    (vS.exp.pow 2).mul (gS i j)
  have S (y : SpaceModel) (hy : y∈Ω) : (G y).transpose=G y := by
    ext a b
    change (Real.exp (v y))^2*g y b a=(Real.exp (v y))^2*g y a b
    rw [sy y hy b a]
  have P (y : SpaceModel) (hy : y∈Ω) :=
    actual_native_spin_conformal_metric_positive (g y) (Real.exp (v y)) (Real.exp_pos _) (po y hy)
  exact actual_native_written_full_curvature_zero_pulls_through_genuine_rechart G f V Ω Vo Ωo fs m J₀ H S P
    x hx flat i j

#print axioms actual_recovery_conformal_metric_commutes_with_same_chart_pull
#print axioms actual_native_written_full_curvature_zero_pulls_through_genuine_rechart
#print axioms actual_recovery_same_conformal_flatness_receipt_through_overlap
end
end EMClassification.Tod3.Recovery