import TOD4_DEGENERATE_END_ACTUAL_NH_ANGULAR_RADIAL_CONNECTION_R2

/-! Exact r-factor of the true upper-radial time/radial
Christoffel. This retains the physical r derivative needed
by the horizon Ricci equation. -/
namespace EMClassification.Tod4
open Set Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenNormSquared
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  ∑ i : Fin 2,∑ j : Fin 2,
    actualNHScreenInverse a b c x i j*actualNHScreenOneForm h₁ h₂ i x*actualNHScreenOneForm h₁ h₂ j x

theorem actualNH_true_radial_time_connection_factor
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0)
    (dl : DifferentiableAt ℝ ellV x) (dh₁ : DifferentiableAt ℝ h₁ x) (dh₂ : DifferentiableAt ℝ h₂ x)
    (rL : chartPartial ellV x 1=0) (r₁ : chartPartial h₁ x 1=0) (r₂ : chartPartial h₂ x 1=0) :
    christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x 1 1 0=
      axisRead 1 x*(ellV x-actualNHScreenNormSquared h₁ h₂ a b c x/2) := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  let Q := (g x)⁻¹
  have C := gnc_written_true_upper_radial_lower_radial_connection
    (fun x=>axisRead 1 x*(axisRead 1 x*ellV x))
    (fun x=>axisRead 1 x*h₁ x) (fun x=>axisRead 1 x*h₂ x) a b c x d 0
  change christoffel g x 1 1 0=
    (chartPartial (fun z=>g z 0 0) x 1+
      Q 1 (actualNHScreenIx 0)*chartPartial (fun z=>g z (actualNHScreenIx 0) 0) x 1+
      Q 1 (actualNHScreenIx 1)*chartPartial (fun z=>g z (actualNHScreenIx 1) 0) x 1)/2 at C
  obtain ⟨D₀,D₁,D₂⟩ := actualNH_actual_Gaussian_radial_derivative_rows
    ellV h₁ h₂ a b c x dl dh₁ dh₂ rL r₁ r₂
  have q₁ : Q 1 (actualNHScreenIx 0)=
      -(axisRead 1 x)*(actualNHScreenInverse a b c x 0 0*h₁ x+
        actualNHScreenInverse a b c x 0 1*h₂ x) :=
    actualNH_same_written_Gaussian_mixed_inverse_radial_factor ellV h₁ h₂ a b c x d 0
  have q₂ : Q 1 (actualNHScreenIx 1)=
      -(axisRead 1 x)*(actualNHScreenInverse a b c x 1 0*h₁ x+
        actualNHScreenInverse a b c x 1 1*h₂ x) :=
    actualNH_same_written_Gaussian_mixed_inverse_radial_factor ellV h₁ h₂ a b c x d 1
  change christoffel g x 1 1 0=_
  rw [C,q₁,q₂,show (fun z=>g z (actualNHScreenIx 0) 0)=(fun z=>g z 0 2) from rfl,
    show (fun z=>g z (actualNHScreenIx 1) 0)=(fun z=>g z 0 3) from rfl]
  change chartPartial (fun z=>g z 0 0) x 1=_ at D₀
  change chartPartial (fun z=>g z 0 2) x 1=_ at D₁
  change chartPartial (fun z=>g z 0 3) x 1=_ at D₂
  rw [D₀,D₁,D₂]
  simp [actualNHScreenNormSquared,Fin.sum_univ_two,actualNHScreenOneForm]
  ring

theorem actualNH_same_true_radial_time_Christoffel_derivative_on_horizon
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (H : axisRead 1 x=0)
    (C : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      DifferentiableAt ℝ ellV y ∧ DifferentiableAt ℝ h₁ y ∧ DifferentiableAt ℝ h₂ y ∧
      chartPartial ellV y 1=0 ∧ chartPartial h₁ y 1=0 ∧ chartPartial h₂ y 1=0)
    (DS : DifferentiableAt ℝ (fun y=>ellV y-actualNHScreenNormSquared h₁ h₂ a b c y/2) x) :
    chartPartial (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y 1 1 0) x 1=
      ellV x-actualNHScreenNormSquared h₁ h₂ a b c x/2 := by
  have E : (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y 1 1 0)=ᶠ[𝓝 x]
      (fun y=>axisRead 1 y*(ellV y-actualNHScreenNormSquared h₁ h₂ a b c y/2)) := by
    filter_upwards [C] with y Y
    exact actualNH_true_radial_time_connection_factor ellV h₁ h₂ a b c y
      Y.1 Y.2.1 Y.2.2.1 Y.2.2.2.1 Y.2.2.2.2.1 Y.2.2.2.2.2.1 Y.2.2.2.2.2.2
  unfold chartPartial
  rw [E.fderiv_eq]
  change chartPartial _ x 1=_
  rw [actualNH_same_written_radial_factor_partial _ _ _ DS,H]
  simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_true_radial_time_connection_factor
#print axioms EMClassification.Tod4.actualNH_same_true_radial_time_Christoffel_derivative_on_horizon