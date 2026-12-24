import C30RTod5TheActualStationaryDensityZeroGivesItsOwnWeightedHarmonicDivergenceAndFlatSourceR2
import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_ERNST_PRESSURE_GEOMETRY_AND_SHIFT_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.RestNewton
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem c30rTod5_the_actual_rest_time_written_slice_reads_the_same_harmonic_flat_source_directly
    {W:Set SpaceTimeModel}(C:RestActualStationaryChart W)(t:ℝ)
    (v Λ σ:SpaceModel→ℝ)(x:SpaceModel)(hx:restTimeWrittenSlice t x∈W)
    (K A D:ℝ)(K0:0≤K)(A0:0≤A)(D0:0≤D)(r1:1≤‖x‖)(n:ℕ):
    let γ:=restActualPhysicalOrbitMetric C.metric∘restTimeWrittenSlice t
    let θ:=restActualPhysicalOrbitShift C.metric∘restTimeWrittenSlice t
    let q:=fun y=>actualOuterNativePressureNormSquare (γ y) (Λ y) (σ y) (θ y)
      (fun j=>normCutSpatialPartial v y j)
    let ζ:=fun y=>σ y/Real.sqrt (1-q y)
    let U:=actualGraphOuterWeightedGradient γ v
    let B:=actualGraphOuterRaisedShift γ θ
    let r:=‖x‖
    let L:=(1+Real.log r)^n
    0<(γ x).det→(∀i j,DifferentiableAt ℝ (fun y=>γ y i j) x)→
    (∀ᶠ y in 𝓝 x,(γ y).transpose=γ y)→
    actualSpatialCoordinateDivergence (fun y i=>actualOuterNativePressureRow (γ y) (Λ y)
      (σ y) (θ y) (fun j=>normCutSpatialPartial v y j) i) x=0→
    DifferentiableAt ℝ σ x→DifferentiableAt ℝ q x→(1/8:ℝ)≤σ x→q x≤1/2→
    (∀i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x)→
    (∀j,DifferentiableAt ℝ (graphDir (endUnitAxis j) v) x)→
    (∀i,DifferentiableAt ℝ (fun y=>U y i) x)→(∀i,DifferentiableAt ℝ (fun y=>B y i) x)→
    (∀i j,|((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j|≤(K*L)*r^(-2:ℝ))→
    (∀i j,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i|≤(K*L)*r^(-3:ℝ))→
    (∀i j,|normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i|≤(K*L)*r^(-3:ℝ))→
    (∀i j,|graphCoreHessian v x i j|≤(K*L)*r^(-(5/2):ℝ))→
    (∀j,|graphDir (endUnitAxis j) v x|≤(K*L)*r^(-(3/2):ℝ))→
    (∀j,|U x j|≤(K*L)*r^(-(3/2):ℝ))→(∀j,|B x j|≤(K*L)*r^(-(3/2):ℝ))→
    (∀i,|normCutSpatialPartial σ x i|≤A*L/r^2)→
    (∀i,|normCutSpatialPartial q x i|≤D/r^2)→
    |graphCoreLaplacian v x|≤(33*(K+8*A+D)^2)*((1+Real.log r)^(n+n)*r^(-(7/2):ℝ)):=by
  have ts:actualGraphOuterTimeSlice t=restTimeWrittenSlice t:=
    funext (actualOuter_harmonic_shift_written_time_slice_is_original_ernst_slice t)
  have hx':actualGraphOuterTimeSlice t x∈W:=by rw [ts];exact hx
  have h:=c30rTod5_the_same_actual_harmonic_density_reduction_gives_the_flat_source_after_the_true_first_and_second_prices
    C t v Λ σ x hx' K A D K0 A0 D0 r1 n
  rw [ts] at h
  exact h

#print axioms c30rTod5_the_actual_rest_time_written_slice_reads_the_same_harmonic_flat_source_directly
end
end EMClassification.Tod4
