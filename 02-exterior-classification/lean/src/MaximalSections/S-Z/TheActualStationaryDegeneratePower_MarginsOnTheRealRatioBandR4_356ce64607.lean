import C30RTod5TheSameDegenerateRoundedStationaryModelHasExactlyTheOriginalRadialCurrentDerivativeAsItsCurvatureR7
import C30RTod5TheTrueScaledDegeneratePowerBarriersPayBothOriginalRadialMeanCurvatureMarginsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ang" => ℝ × ℝ

/-- The two original physical power barriers on a fixed ratio band:
the sign is for the true full-dimensional normal divergence, not an
assumed radial scalar. Comparison retains both stationary angular
contributions (zero divergence in their actual same positive metric).
No separate angle restriction near any of the band endpoints is used. -/
theorem c30rTod5_the_original_scaled_degenerate_power_heights_give_their_own_actual_pressure_and_both_full_curvature_margins
    (G : Cov2) (O : Set SpaceTimeModel) (OO : IsOpen O) (z : SpaceTimeModel) (Z : z∈O)
    (Γ : Ang → ℝ) (γ : Ang → Matrix (Fin 2) (Fin 2) ℝ) (W Y : Ang → Ang)
    (model : ∀ y∈O,
      let θ := c30rTod5DegenerateNativeAngle y
      G y = c30rTod5DegenerateStationaryPhysicalMatrix (Γ θ) (y 1) (γ θ)
        (c30rTod5DegenerateAngleSlots (W θ)) (c30rTod5DegenerateAngleSlots (Y θ)))
    (pos : ∀ y∈O, let θ := c30rTod5DegenerateNativeAngle y
      0 < Γ θ ∧ 0 < (γ θ).det ∧ 0 < y 1)
    (gD : MetricJetAt G z) (gI : MetricJetAt (fun y => (G y)⁻¹) z)
    (gS : (G z).transpose = G z)
    (θ : Ang) (θz : θ = c30rTod5DegenerateNativeAngle z)
    (ΓD : DifferentiableAt ℝ Γ θ)
    (dD : DifferentiableAt ℝ (fun a => Real.sqrt (γ a).det) θ)
    (WD : DifferentiableAt ℝ W θ) (YD : DifferentiableAt ℝ Y θ)
    (ΓW : fderiv ℝ Γ θ (W θ) = 0) (ΓY : fderiv ℝ Γ θ (Y θ) = 0)
    (divW : c30rTod5ActualPlaneVectorDivergence (fun a => Real.sqrt (γ a).det • W a) θ = 0)
    (divY : c30rTod5ActualPlaneVectorDivergence (fun a => Real.sqrt (γ a).det • Y a) θ = 0)
    (p L a Γmax : ℝ) (p₀ : 0 < p) (p₁ : p < 1) (L₀ : 0 < L)
    (a₀ : 0 ≤ a) (small : a ≤ 1 / (4 * (L*p+1)))
    (Γbd : Γ θ ≤ Γmax) (band : z 1 ∈ Icc (1/2 : ℝ) 2) :
    let C := L*p*(2-p) / (2*Real.sqrt Γmax)
    let P := fun (A : ℝ) (y : SpaceTimeModel) (j : Ix3) =>
      if j = 0 then c30rTod5DegenerateScaledPowerSlope L p A (y 1) else 0
    0 < C ∧
      ((3/4 : ℝ) / (Γ θ * (z 1)^2)) ≤ stationaryGraphPressure G (P a) z ∧
      ((3/4 : ℝ) / (Γ θ * (z 1)^2)) ≤ stationaryGraphPressure G (P (-a)) z ∧
      chartVectorDivergence G (stationaryGraphNormalCoord G (P a)) z ≤ -C*a ∧
      C*a ≤ chartVectorDivergence G (stationaryGraphNormalCoord G (P (-a))) z := by
  intro C P
  let r : ℝ := z 1
  let X : SpaceTimeModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix4 => ℝ) 1
  let B := c30rTod5DegenerateScaledPowerSlope L p
  have gp : 0 < Γ θ := by rw [θz]; exact (pos z Z).1
  have tp : 0 < (γ θ).det := by rw [θz]; exact (pos z Z).2.1
  have rp : 0 < r := (pos z Z).2.2
  obtain ⟨cp,qpos,qneg,sgn₁,sgn₂⟩ :=
    c30rTod5_the_actual_degenerate_model_on_its_whole_fixed_ratio_band_has_two_strict_radial_mean_margins
      (Γ θ) Γmax 1 L p a r gp Γbd zero_lt_one L₀ p₀ p₁ a₀ small band
  have slopeD (A : ℝ) : DifferentiableAt ℝ (B A) r := by
    have D := Real.hasDerivAt_rpow_const (p := -p-1) (x := r) (Or.inl rp.ne')
    change DifferentiableAt ℝ (fun s : ℝ => (-(L*p)*A) * s^(-p-1)) r
    exact (D.const_mul (-(L*p)*A)).differentiableAt
  have core (A : ℝ) (q : (3/4 : ℝ) ≤ 1-r^4*(B A r)^2) :
      ((3/4 : ℝ) / (Γ θ * r^2)) ≤ stationaryGraphPressure G (P A) z ∧
      chartVectorDivergence G (stationaryGraphNormalCoord G (P A)) z =
        deriv (c30rTod5DegenerateRadialDensityFlux (Γ θ) 1 L p A) r / (Γ θ*1) := by
    let Q := fun s : ℝ => s^3*B A s/Real.sqrt (1-s^4*(B A s)^2)
    let D := fun s : ℝ => 1-s^4*(B A s)^2
    have Di : DifferentiableAt ℝ (fun s : ℝ => s) r := differentiableAt_id
    have C₁ : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) r := differentiableAt_const _
    have DD : DifferentiableAt ℝ D r := C₁.sub ((Di.pow 4).mul ((slopeD A).pow 2))
    have Dp : 0 < D r := (by norm_num : (0 : ℝ) < 3/4).trans_le q
    have QD : DifferentiableAt ℝ Q r :=
      ((Di.pow 3).mul (slopeD A)).div (DD.sqrt Dp.ne') (Real.sqrt_pos.2 Dp).ne'
    have xCont : Tendsto (X : SpaceTimeModel → ℝ) (𝓝 z) (𝓝 r) :=
      X.continuous.continuousAt
    have dCont : Tendsto D (𝓝 r) (𝓝 (D r)) := DD.continuousAt
    have dYP : ∀ᶠ y in 𝓝 z, 0 < D (y 1) :=
      (dCont.comp xCont).eventually (lt_mem_nhds Dp)
    obtain ⟨U,Us,Uo,zU⟩ := mem_nhds_iff.mp
      (inter_mem (OO.mem_nhds Z) (show {y : SpaceTimeModel | 0 < D (y 1)} ∈ 𝓝 z from dYP))
    have readU (y : SpaceTimeModel) (yU : y∈U) :
        let θ := c30rTod5DegenerateNativeAngle y
        0 < Γ θ ∧ 0 < (γ θ).det ∧ 0 < y 1 ∧ 0 < 1-(y 1)^4*(B A (y 1))^2 :=
      ⟨(pos y (Us yU).1).1,(pos y (Us yU).1).2.1,(pos y (Us yU).1).2.2,(Us yU).2⟩
    have pD (j : Ix3) : DifferentiableAt ℝ (fun y => P A y j) z := by
      by_cases j₀ : j=0
      · have E : (fun y : SpaceTimeModel => P A y j) = B A ∘ (X : SpaceTimeModel → ℝ) := by
          funext y
          change (if j=0 then B A (X y) else 0) = B A (X y)
          rw [if_pos j₀]
        rw [E]
        exact (slopeD A).comp z X.differentiableAt
      · simp only [P,j₀,ite_false]
        exact differentiableAt_const _
    have slopeRead (y : SpaceTimeModel) (j : Ix3) :
        P A y j = if j=0 then B A (y 1) else 0 := rfl
    have gRead : G z = c30rTod5DegenerateStationaryPhysicalMatrix (Γ θ) r (γ θ)
        (c30rTod5DegenerateAngleSlots (W θ)) (c30rTod5DegenerateAngleSlots (Y θ)) := by
      rw [θz]
      exact model z Z
    have pRead := (c30rTod5_the_original_degenerate_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
      G (P A) z (Γ θ) r (B A r) (γ θ) (c30rTod5DegenerateAngleSlots (W θ))
      (c30rTod5DegenerateAngleSlots (Y θ)) gp rp tp gRead (slopeRead z) Dp).1
    have expr :
        chartVectorDivergence G (stationaryGraphNormalCoord G (P A)) z =
          deriv Q r / Real.sqrt (Γ θ) :=
      c30rTod5_the_actual_degenerate_stationary_model_has_the_exact_radial_current_divergence_through_its_real_rounded_join
        G (P A) U Uo z zU Γ γ W Y id (B A) (fun y yU => model y (Us yU).1)
        (fun y _ => slopeRead y) readU gD gI gS pD θ θz ΓD dD WD YD ΓW ΓY divW divY
        (deriv Q r) QD.hasDerivAt
    have nativeDensity : deriv (c30rTod5DegenerateRadialDensityFlux (Γ θ) 1 L p A) r =
        Real.sqrt (Γ θ) * deriv Q r := by
      have read : c30rTod5DegenerateRadialDensityFlux (Γ θ) 1 L p A =ᶠ[𝓝 r]
          (fun s : ℝ => Real.sqrt (Γ θ) * Q s) := Filter.Eventually.of_forall (fun s => by
        unfold c30rTod5DegenerateRadialDensityFlux
        dsimp only [Q,B]
        ring)
      exact ((QD.hasDerivAt.const_mul _).congr_of_eventuallyEq read).deriv
    refine ⟨?_,?_⟩
    · rw [pRead]
      exact div_le_div_of_nonneg_right q (mul_nonneg gp.le (sq_nonneg r))
    · rw [expr,nativeDensity,mul_one]
      have sq : Real.sqrt (Γ θ) * Real.sqrt (Γ θ) = Γ θ := Real.mul_self_sqrt gp.le
      apply (div_eq_div_iff (Real.sqrt_pos.2 gp).ne' gp.ne').2
      calc
        deriv Q r * Γ θ = deriv Q r * (Real.sqrt (Γ θ) * Real.sqrt (Γ θ)) :=
          congrArg (fun t : ℝ => deriv Q r * t) sq.symm
        _ = (Real.sqrt (Γ θ) * deriv Q r) * Real.sqrt (Γ θ) := by ring
  obtain ⟨P₁,H₁⟩ := core a qpos
  obtain ⟨P₂,H₂⟩ := core (-a) qneg
  refine ⟨cp,P₁,P₂,?_,?_⟩
  · rw [H₁]
    exact sgn₁
  · rw [H₂]
    exact sgn₂

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_scaled_degenerate_power_heights_give_their_own_actual_pressure_and_both_full_curvature_margins