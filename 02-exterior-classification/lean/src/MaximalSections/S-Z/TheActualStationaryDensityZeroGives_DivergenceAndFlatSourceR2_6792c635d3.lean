import C30RTod5TheSameFinalHarmonicChartTurnsItsPhysicalMaximalGraphIntoOneExactNewtonProfileR3
import C30RTod5TheSameUncutZeroGraphHasItsActualDensitizedMaximalEquationInTheOriginalHarmonicCoordinatesR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.RestNewton
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

/-- The outgoing density here is the same one in the actual zero
section's PDE, not a set of additional lapse or curvature data for it. -/
theorem c30rTod5_the_original_density_current_gives_the_two_weighted_divergences_in_the_same_true_harmonic_chart
    {W:Set SpaceTimeModel}(C:RestActualStationaryChart W)(t:ℝ)
    (v Λ σ:SpaceModel→ℝ)(x:SpaceModel)(hx:actualGraphOuterTimeSlice t x∈W):
    let γ:=restActualPhysicalOrbitMetric C.metric∘actualGraphOuterTimeSlice t
    let θ:=restActualPhysicalOrbitShift C.metric∘actualGraphOuterTimeSlice t
    let q:=fun y=>actualOuterNativePressureNormSquare (γ y) (Λ y) (σ y) (θ y)
      (fun j=>normCutSpatialPartial v y j)
    let ζ:=fun y=>σ y/Real.sqrt (1-q y)
    let U:=actualGraphOuterWeightedGradient γ v
    let B:=actualGraphOuterRaisedShift γ θ
    let Ξ:=fun y i=>ζ y*(U y i+B y i)
    0<(γ x).det→(∀i j,DifferentiableAt ℝ (fun y=>γ y i j) x)→
    (∀ᶠ y in 𝓝 x,(γ y).transpose=γ y)→
    (∀i,DifferentiableAt ℝ (fun y=>Ξ y i) x)→
    actualSpatialCoordinateDivergence (fun y i=>actualOuterNativePressureRow (γ y) (Λ y)
      (σ y) (θ y) (fun j=>normCutSpatialPartial v y j) i) x=0→
    actualHorizontalIntrinsicDivergence γ B x=0 ∧ actualHorizontalIntrinsicDivergence γ Ξ x=0:=by
  intro γ θ q ζ U B Ξ g gd gs fd eq
  refine ⟨actualGraph_original_harmonic_shift_divergence_zero_on_same_slice C t x hx,?_⟩
  have density(i:Ix3):(fun y=>actualOuterNativePressureRow (γ y) (Λ y) (σ y) (θ y)
      (fun j=>normCutSpatialPartial v y j) i)=fun y=>actualHorizontalChartDensity γ y*Ξ y i:=by
    funext y
    change Real.sqrt (γ y).det * ζ y * (((γ y)⁻¹ *ᵥ (fun j=>normCutSpatialPartial v y j+θ y j)) i)=
      Real.sqrt (γ y).det*(ζ y*(U y i+B y i))
    have S:(((γ y)⁻¹ *ᵥ (fun j=>normCutSpatialPartial v y j+θ y j)) i)=U y i+B y i:=by
      change (∑j:Ix3,(γ y)⁻¹ i j*(normCutSpatialPartial v y j+θ y j))=_
      simp only [mul_add,Finset.sum_add_distrib,U,B,actualGraphOuterWeightedGradient,actualGraphOuterRaisedShift]
    rw [S]
    ring
  change (∑i:Ix3,normCutSpatialPartial (fun y=>actualOuterNativePressureRow (γ y) (Λ y)
      (σ y) (θ y) (fun j=>normCutSpatialPartial v y j) i) x i)=0 at eq
  simp_rw [density] at eq
  have R:=actualHorizontal_density_divergence_true γ Ξ x g gd gs fd
  simp only [actualHorizontal_axes_same_as_intrinsic] at R
  change (∑i:Ix3,normCutSpatialPartial (fun y=>actualHorizontalChartDensity γ y*Ξ y i) x i)=_ at R
  exact (mul_eq_zero.mp (R.symm.trans eq)).resolve_left (Real.sqrt_pos.mpr g).ne'

/-- The genuine flat source using only the already measured density
law and derivative prices.  In particular no artificial graph normal
is used in the reduction to the fixed harmonic spatial Laplacian. -/
theorem c30rTod5_the_same_actual_harmonic_density_reduction_gives_the_flat_source_after_the_true_first_and_second_prices
    {W:Set SpaceTimeModel}(C:RestActualStationaryChart W)(t:ℝ)
    (v Λ σ:SpaceModel→ℝ)(x:SpaceModel)(hx:actualGraphOuterTimeSlice t x∈W)
    (K A D:ℝ)(K0:0≤K)(A0:0≤A)(D0:0≤D)(r1:1≤‖x‖)(n:ℕ):
    let γ:=restActualPhysicalOrbitMetric C.metric∘actualGraphOuterTimeSlice t
    let θ:=restActualPhysicalOrbitShift C.metric∘actualGraphOuterTimeSlice t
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
  intro γ θ q ζ U B r L det gd gs eq σd qd sl qh dI dv dU dB
    kI kdI kΓ kH kV kU kB kσ kQ
  let M:=K+8*A+D
  have M0:0≤M:=by dsimp only [M];positivity
  have r0:0<r:=zero_lt_one.trans_le r1
  have L1:1≤L:=one_le_pow₀ (by linarith only [Real.log_nonneg r1])
  have L0:0≤L:=zero_le_one.trans L1
  have sp:0<σ x:=(by norm_num:(0:ℝ)<1/8).trans_le sl
  have qp:0<1-q x:=by linarith only [qh]
  have ζp:0<ζ x:=div_pos sp (Real.sqrt_pos.mpr qp)
  have a:DifferentiableAt ℝ (fun y=>Real.sqrt (1-q y)) x:=(qd.const_sub 1).sqrt qp.ne'
  have ζd:DifferentiableAt ℝ ζ x:=by
    have z:DifferentiableAt ℝ (fun y=>σ y*(Real.sqrt (1-q y))⁻¹) x:=
      σd.mul (a.inv (Real.sqrt_pos.mpr qp).ne')
    simpa only [ζ,div_eq_mul_inv] using z
  have wave:=c30rTod5_the_original_density_current_gives_the_two_weighted_divergences_in_the_same_true_harmonic_chart
    C t v Λ σ x hx det gd gs (fun i=>ζd.mul ((dU i).add (dB i))) eq
  have g(b:ℝ):(K*L)*r^b≤(M*L)*r^b:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp only [M];linarith only [A0,D0]) L0)
    (Real.rpow_nonneg r0.le _)
  have zB(i:Ix3):|normCutSpatialPartial ζ x i/ζ x|≤(M*L)*r^(-2:ℝ):=by
    have E:=actualOuter_original_zeta_log_gradient_pays_same_first_weight
      σ q x i σd qd sl qh r L A D r0 L1 A0 D0 (kσ i) (kQ i)
    change |normCutSpatialPartial ζ x i/ζ x|≤(8*A+D)*L/r^2 at E
    have p:(8*A+D)≤M:=by dsimp only [M];linarith only [K0]
    rw [show r^(-2:ℝ)=(r^2)⁻¹ by rw [Real.rpow_neg r0.le,Real.rpow_two]]
    simpa only [div_eq_mul_inv] using E.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p L0) (sq_nonneg r))
  have P:=actualGraph_outer_same_true_flat_Laplace_source_price γ v ζ θ x r1 (M*L)
    (mul_nonneg M0 L0) ζp ζd dI dv dU dB wave.1 wave.2
    (fun i j=>(kI i j).trans (g _)) (fun i j=>(kdI i j).trans (g _))
    (fun i j=>(kΓ i j).trans (g _)) (fun i j=>(kH i j).trans (g _))
    (fun j=>(kV j).trans (g _)) (fun j=>(kU j).trans (g _)) (fun j=>(kB j).trans (g _)) zB
  change |graphCoreLaplacian v x|≤33*(M*L)^2*r^(-(7/2):ℝ) at P
  refine P.trans_eq ?_
  dsimp only [M,L]
  rw [pow_add]
  ring

#print axioms c30rTod5_the_original_density_current_gives_the_two_weighted_divergences_in_the_same_true_harmonic_chart
#print axioms c30rTod5_the_same_actual_harmonic_density_reduction_gives_the_flat_source_after_the_true_first_and_second_prices
end
end EMClassification.Tod4

