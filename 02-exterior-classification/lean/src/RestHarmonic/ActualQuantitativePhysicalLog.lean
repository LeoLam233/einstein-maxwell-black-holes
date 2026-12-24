import integration_tod3.RestActualPhysicalFiniteNewtonIteration
import integration_tod3.RestNewtonActualQuantitativeRates

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 RestNewton
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section
set_option autoImplicit false

/-! Quantitative first two lines of C30R (rest) on the
same actual physical state, prior to the separate all-finite-
orders bootstrap. -/
theorem rest_actual_same_critical_jet_log_prices
    (W : SpaceModel→ℝ) (b C A : ℝ) (init : actualRestInitialJets W b C)
    (source : actualRestCriticalSourceBound (graphCoreLaplacian W) A)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    let μ := actualRestCriticalCoefficient W
    let V := (volume : Measure SpaceModel).real (closedBall 0 1)
    let K := graphNewtonScale*A*(34*V+240*Real.pi)
    |W x-μ*‖x‖⁻¹|≤K*((1+Real.log ‖x‖)/‖x‖^2) ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) W x+μ*‖x‖^(-3:ℝ)*x i|≤
        K*((1+Real.log ‖x‖)/‖x‖^3) := by
  let r := ‖x‖
  let μ := actualRestCriticalCoefficient W
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  let K := 34*V+240*Real.pi
  have V0 : 0≤V := ENNReal.toReal_nonneg
  have κ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have A0 := source.1
  have r0 : 0<r := by linarith only [r2]
  have l : Real.log (r/2)≤Real.log r := Real.log_le_log (half_pos r0) (by linarith only [r0])
  have g0 : 0≤Real.log r := Real.log_nonneg ((show (1:ℝ)≤2 by norm_num).trans r2)
  have W1 : 2*V+32*Real.pi+8*Real.pi*Real.log (r/2)≤K*(1+Real.log r) := by
    have H := mul_le_mul_of_nonneg_left l (by positivity : 0≤8*Real.pi)
    have J := mul_nonneg (by positivity : 0≤(34*V+232*Real.pi)) g0
    have T := add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) V0)
      (by positivity : 0≤208*Real.pi)
    unfold K
    linarith only [H,J,T]
  have W2 : 32*V+72*Real.pi+128*Real.pi*Real.log (r/2)≤K*(1+Real.log r) := by
    have H := mul_le_mul_of_nonneg_left l (by positivity : 0≤128*Real.pi)
    have J := mul_nonneg (by positivity : 0≤(34*V+112*Real.pi)) g0
    have T := add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) V0)
      (by positivity : 0≤168*Real.pi)
    unfold K
    linarith only [H,J,T]
  obtain ⟨E,F⟩ := actual_rest_same_field_critical_mass_and_gradient W b C A init source x r2
  refine ⟨E.trans ?_,fun i=>(F i).trans ?_⟩
  · change graphNewtonScale*(A*(2*V+32*Real.pi+8*Real.pi*Real.log (r/2))/r^2)≤_
    have W := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right W1 (sq_nonneg r)) (mul_nonneg κ A0)
    change _≤graphNewtonScale*A*K*((1+Real.log r)/r^2)
    calc
      _=graphNewtonScale*A*((2*V+32*Real.pi+8*Real.pi*Real.log (r/2))/r^2) := by ring
      _≤graphNewtonScale*A*(K*(1+Real.log r)/r^2) := W
      _=_ := by ring
  · rw [actual_rest_critical_gradient_exact_price A r r2]
    have W := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right W2 (by positivity : 0≤r^3)) (mul_nonneg κ A0)
    change _≤graphNewtonScale*A*K*((1+Real.log r)/r^3)
    calc
      _=graphNewtonScale*A*((32*V+72*Real.pi+128*Real.pi*Real.log (r/2))/r^3) := by ring
      _≤graphNewtonScale*A*(K*(1+Real.log r)/r^3) := W
      _=_ := by ring

theorem rest_actual_true_critical_log_zeroth_first_uniform
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) :
    ∃ K≥0,∀ x : SpaceModel,max (2*L.radius) 2<‖x‖→∀ k,
      let μ := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ k))
      |C.state τ k x-μ*‖x‖⁻¹|≤K*((1+Real.log ‖x‖)/‖x‖^2) ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) (C.state τ k) x+μ*‖x‖^(-3:ℝ)*x i|≤
        K*((1+Real.log ‖x‖)/‖x‖^3) := by
  let V₀ := (volume : Measure SpaceModel).real (closedBall 0 1)
  let p (k : RestPhysicalComponent) := graphNewtonScale*L.sourcePrice k*(34*V₀+240*Real.pi)
  let K := ∑ k,p k
  have p0 (k : RestPhysicalComponent) : 0≤p k := by
    have v0 : 0≤V₀ := ENNReal.toReal_nonneg
    have k0 : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
    have a0 := (L.critical k).1
    change 0≤graphNewtonScale*L.sourcePrice k*(34*V₀+240*Real.pi)
    positivity
  have pK (k : RestPhysicalComponent) : p k≤K :=
    Finset.single_le_sum (fun j _=>p0 j) (Finset.mem_univ k)
  refine ⟨K,Finset.sum_nonneg (fun j _=>p0 j),?_⟩
  intro x hx k
  have r2 : 2≤‖x‖ := ((le_max_right _ _).trans_lt hx).le
  have log0 := Real.log_nonneg ((show (1:ℝ)≤2 by norm_num).trans r2)
  have r0 : 0<‖x‖ := by linarith only [r2]
  have H := rest_actual_same_critical_jet_log_prices _ 1 (L.initialPrice k) (L.sourcePrice k)
    (L.initial k) (L.critical k) x r2
  obtain ⟨E,D⟩ := rest_actual_filled_tail_same_zeroth_first L.radius L.radius_pos
    (C.state τ k) x ((le_max_left _ _).trans_lt hx)
  dsimp only at H
  simp_rw [E,D] at H
  exact ⟨H.1.trans (mul_le_mul_of_nonneg_right (pK k) (by positivity)),fun i=>
    (H.2 i).trans (mul_le_mul_of_nonneg_right (pK k) (by positivity))⟩

#print axioms rest_actual_same_critical_jet_log_prices
#print axioms rest_actual_true_critical_log_zeroth_first_uniform
end
end EMClassification.Tod3.RestHarmonic