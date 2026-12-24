import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_MAXIMAL_FLUX_TO_ORBIT_PDE_R4
import TOD4_GRAPH_ACTUAL_OUTER_ORIGINAL_HARMONIC_SHIFT_SAME_SLICE_R3
import TOD4_GRAPH_ACTUAL_OUTER_SAME_FLAT_SOURCE_RATE_R4
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_ZETA_LOG_FIRST_WEIGHT_FROM_SAME_PRESSURE
import TOD4_GRAPH_ACTUAL_OUTER_SUPERCRITICAL_SOURCE_LOG_ABSORPTION

namespace EMClassification.Tod4
open Set Function Filter Matrix Metric
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The weighted PDE is not additional data on the final section.
In the original harmonic time chart it is read from the same physical
maximal graph and shift. In particular the shift term really disappears
under the original harmonic equation, before any estimate is made. -/
theorem c30rTod5_the_same_final_graph_retains_both_physical_outer_divergence_rows
    {W : Set SpaceTimeModel} (C : RestActualStationaryChart W) (t : ℝ)
    (h G : SpatialCov2) (v Λ σ : SpaceModel→ℝ) (V raised X : SpaceModel→Ix3→ℝ)
    (x : SpaceModel) (hx : actualGraphOuterTimeSlice t x∈W) :
    let γ := restActualPhysicalOrbitMetric C.metric ∘ actualGraphOuterTimeSlice t
    let θ := restActualPhysicalOrbitShift C.metric ∘ actualGraphOuterTimeSlice t
    let Q := fun y=>V y ⬝ᵥ raised y
    let ζ := fun y=>σ y/Real.sqrt (1-Q y)
    let U := actualGraphOuterWeightedGradient γ v
    let B := actualGraphOuterRaisedShift γ θ
    let Ξ := fun y i=>ζ y*(U y i+B y i)
    0<(γ x).det →
    (∀ i j,DifferentiableAt ℝ (fun y=>γ y i j) x) →
    (∀ᶠ y in 𝓝 x,(γ y).transpose=γ y) →
    (∀ᶠ y in 𝓝 x,0<Λ y ∧ 0<(G y).det ∧ IsUnit (γ y).det ∧
      G y=((Λ y)^2)⁻¹ • γ y ∧
      V y=σ y • (fun j=>normCutSpatialPartial v y j+θ y j) ∧
      (∀ i j,h y i j=G y i j-V y i*V y j) ∧ G y *ᵥ raised y=V y ∧
      0<1-Q y ∧ X y=(-(Λ y*(Real.sqrt (1-Q y))⁻¹^2)) • raised y) →
    (∀ i,DifferentiableAt ℝ (fun y=>Ξ y i) x) →
    horizontalDensitizedDivergence (actualHorizontalChartDensity h) X x=0 →
    actualHorizontalIntrinsicDivergence γ B x=0 ∧
    actualHorizontalIntrinsicDivergence γ Ξ x=0 := by
  intro γ θ Q ζ U B Ξ D d S data dΞ maxlaw
  exact ⟨actualGraph_original_harmonic_shift_divergence_zero_on_same_slice C t x hx,
    actualOuter_same_horizontal_maximality_reads_actual_orbit_weighted_PDE
      h γ G v Λ σ θ V raised X x D d S data dΞ maxlaw⟩

/-- Apply the stationary maximal flux and Newton estimates with the
Minkowskian logarithmic allowance of the actual harmonic chart. At every
radius the true first and second slopes are those of one function v.
The bound for d log ζ is computed from the physical pressure, rather
than assigned to a new scalar. The output coefficient is exactly the
Newton coefficient of this same filled v. -/
theorem c30rTod5_the_same_true_horizontal_outer_graph_has_the_original_flat_source_and_its_own_Newton_profile
    {W : Set SpaceTimeModel} (C : RestActualStationaryChart W) (t : ℝ)
    (h G : SpatialCov2) (v Λ σ : SpaceModel→ℝ) (V raised X : SpaceModel→Ix3→ℝ)
    (S R K A B₀ : ℝ) (n : ℕ) (R₁ : 1≤R) (SR : S<R)
    (K₀ : 0≤K) (A₀ : 0≤A) (B₀₀ : 0≤B₀)
    (vS : ContDiffOn ℝ ∞ v {x : SpaceModel | S<‖x‖})
    (vJ : RestActualExteriorFirstJetRate v (1/2:ℝ)) :
    let γ := restActualPhysicalOrbitMetric C.metric ∘ actualGraphOuterTimeSlice t
    let θ := restActualPhysicalOrbitShift C.metric ∘ actualGraphOuterTimeSlice t
    let Q := fun y=>V y ⬝ᵥ raised y
    let ζ := fun y=>σ y/Real.sqrt (1-Q y)
    let U := actualGraphOuterWeightedGradient γ v
    let B := actualGraphOuterRaisedShift γ θ
    let Ξ := fun y i=>ζ y*(U y i+B y i)
    let L := fun r : ℝ=>(1+Real.log r)^n
    let μ := actualRestCriticalCoefficient (restOuterFilledTail R v)
    (∀ x : SpaceModel,2*R<‖x‖→actualGraphOuterTimeSlice t x∈W ∧
      0<(γ x).det ∧ (∀ i j,DifferentiableAt ℝ (fun y=>γ y i j) x) ∧
      (∀ᶠ y in 𝓝 x,(γ y).transpose=γ y) ∧
      (∀ᶠ y in 𝓝 x,0<Λ y ∧ 0<(G y).det ∧ IsUnit (γ y).det ∧
        G y=((Λ y)^2)⁻¹ • γ y ∧
        V y=σ y • (fun j=>normCutSpatialPartial v y j+θ y j) ∧
        (∀ i j,h y i j=G y i j-V y i*V y j) ∧ G y *ᵥ raised y=V y ∧
        0<1-Q y ∧ X y=(-(Λ y*(Real.sqrt (1-Q y))⁻¹^2)) • raised y) ∧
      (∀ i,DifferentiableAt ℝ (fun y=>Ξ y i) x) ∧
      horizontalDensitizedDivergence (actualHorizontalChartDensity h) X x=0) →
    (∀ x : SpaceModel,2*R<‖x‖→
      DifferentiableAt ℝ σ x ∧ DifferentiableAt ℝ Q x ∧ (1/8:ℝ)≤σ x ∧ Q x≤1/2 ∧
      (∀ i j,DifferentiableAt ℝ (fun y=>(γ y)⁻¹ i j) x) ∧
      (∀ j,DifferentiableAt ℝ (graphDir (endUnitAxis j) v) x) ∧
      (∀ i,DifferentiableAt ℝ (fun y=>U y i) x) ∧
      (∀ i,DifferentiableAt ℝ (fun y=>B y i) x)) →
    (∀ x : SpaceModel,2*R<‖x‖→
      let r := ‖x‖
      let k := K*L r
      (∀ i j,|((1:Matrix Ix3 Ix3 ℝ) i j)-(γ x)⁻¹ i j|≤k*r^(-2:ℝ)) ∧
      (∀ i j,|normCutSpatialPartial (fun y=>(γ y)⁻¹ i j) x i|≤k*r^(-3:ℝ)) ∧
      (∀ i j,|normCutIntrinsicGamma γ x (endUnitAxis i) (endUnitAxis j) i|≤k*r^(-3:ℝ)) ∧
      (∀ i j,|graphCoreHessian v x i j|≤k*r^(-(5/2):ℝ)) ∧
      (∀ j,|graphDir (endUnitAxis j) v x|≤k*r^(-(3/2):ℝ)) ∧
      (∀ j,|U x j|≤k*r^(-(3/2):ℝ)) ∧ (∀ j,|B x j|≤k*r^(-(3/2):ℝ)) ∧
      (∀ i,|normCutSpatialPartial σ x i|≤A*L r/r^2) ∧
      (∀ i,|normCutSpatialPartial Q x i|≤B₀/r^2)) →
    (∀ x,2*R<‖x‖→
      |graphCoreLaplacian v x|≤33*(K+8*A+B₀)^2*
        ((1+Real.log ‖x‖)^(n+n)*‖x‖^(-(7/2):ℝ))) ∧
    ∃ D≥0,∀ x,2*R<‖x‖→|v x-μ*‖x‖⁻¹|≤D*‖x‖^(-(4/3):ℝ) ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) v x+μ*‖x‖^(-3:ℝ)*x i|≤D*‖x‖^(-(7/3):ℝ) := by
  intro γ θ Q ζ U B Ξ L μ room dif rate
  let M := K+8*A+B₀
  have M₀ : 0≤M := by dsimp only [M]; positivity
  have src (x : SpaceModel) (H : 2*R<‖x‖) :
      |graphCoreLaplacian v x|≤(33*M^2)*((1+Real.log ‖x‖)^(n+n)*‖x‖^(-(7/2):ℝ)) := by
    rcases room x H with ⟨hx,det,dγ,sy,geo,dΞ,maxlaw⟩
    rcases dif x H with ⟨dσ,dQ,σlo,Qhi,dI,dv,dU,dB⟩
    rcases rate x H with ⟨kI,kdI,kΓ,kDsq,kD,kU,kB,kσ,kQ⟩
    let r := ‖x‖
    have r₁ : 1≤r := by dsimp only [r]; linarith only [R₁,H]
    have r₀ : 0<r := zero_lt_one.trans_le r₁
    have L₁ : 1≤L r := by
      dsimp only [L]
      exact one_le_pow₀ (by linarith only [Real.log_nonneg r₁])
    have L₀ := zero_le_one.trans L₁
    have σp : 0<σ x := lt_of_lt_of_le (by norm_num) σlo
    have Np : 0<1-Q x := by linarith only [Qhi]
    have ζp : 0<ζ x := div_pos σp (Real.sqrt_pos.mpr Np)
    have dS : DifferentiableAt ℝ (fun y : SpaceModel=>Real.sqrt (1-Q y)) x := by
      have oneD : DifferentiableAt ℝ (fun _ : SpaceModel=>(1:ℝ)) x := by fun_prop
      have a := (oneD.sub dQ).sqrt Np.ne'
      change DifferentiableAt ℝ (fun y=>Real.sqrt (1-Q y)) x at a
      exact a
    have invS : DifferentiableAt ℝ (fun q : ℝ=>q⁻¹) (Real.sqrt (1-Q x)) :=
      differentiableAt_inv (Real.sqrt_pos.mpr Np).ne'
    have dIs : DifferentiableAt ℝ (fun y : SpaceModel=>(Real.sqrt (1-Q y))⁻¹) x :=
      invS.comp x dS
    have ζd : DifferentiableAt ℝ ζ x := by
      have a := dσ.mul dIs
      change DifferentiableAt ℝ (fun y=>σ y*(Real.sqrt (1-Q y))⁻¹) x at a
      simpa only [ζ,div_eq_mul_inv] using a
    have wave := c30rTod5_the_same_final_graph_retains_both_physical_outer_divergence_rows
      C t h G v Λ σ V raised X x hx det dγ sy geo dΞ maxlaw
    have grow (a : ℝ) : (K*L r)*r^a≤(M*L r)*r^a := by
      have k : K≤M := by dsimp only [M]; linarith only [A₀,B₀₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k L₀) (Real.rpow_nonneg r₀.le _)
    have ζB (i : Ix3) : |normCutSpatialPartial ζ x i/ζ x|≤(M*L r)*r^(-2:ℝ) := by
      have E := actualOuter_original_zeta_log_gradient_pays_same_first_weight
        σ Q x i dσ dQ σlo Qhi r (L r) A B₀ r₀ L₁ A₀ B₀₀ (kσ i) (kQ i)
      change |normCutSpatialPartial ζ x i/ζ x|≤(8*A+B₀)*L r/r^2 at E
      have p : (8*A+B₀)≤M := by dsimp only [M]; linarith only [K₀]
      rw [show r^(-2:ℝ)=(r^2)⁻¹ by rw [Real.rpow_neg r₀.le]; norm_num]
      simpa only [div_eq_mul_inv] using E.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right p L₀) (sq_nonneg r))
    have P := actualGraph_outer_same_true_flat_Laplace_source_price γ v ζ θ x r₁ (M*L r)
      (mul_nonneg M₀ L₀) ζp ζd dI dv dU dB wave.1 wave.2
      (fun i j=>(kI i j).trans (grow _)) (fun i j=>(kdI i j).trans (grow _))
      (fun i j=>(kΓ i j).trans (grow _)) (fun i j=>(kDsq i j).trans (grow _))
      (fun j=>(kD j).trans (grow _)) (fun j=>(kU j).trans (grow _))
      (fun j=>(kB j).trans (grow _)) ζB
    change |graphCoreLaplacian v x|≤33*(M*L r)^2*r^(-(7/2):ℝ) at P
    refine P.trans_eq ?_
    dsimp only [r,L]
    rw [pow_add]
    ring
  exact ⟨src,actualGraph_outer_Newton_same_height_from_log_source v S R (33*M^2) R₁ SR
    (by positivity) (n+n) vS vJ src⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_final_graph_retains_both_physical_outer_divergence_rows
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_horizontal_outer_graph_has_the_original_flat_source_and_its_own_Newton_profile
