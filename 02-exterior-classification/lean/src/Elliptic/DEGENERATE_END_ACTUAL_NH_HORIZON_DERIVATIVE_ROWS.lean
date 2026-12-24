import TOD4_DEGENERATE_END_ACTUAL_NH_TANGENTIAL_CONNECTION_ROWS

/-! Real derivatives of the same near-horizon connection in the
written physical GNC: the retained r factor is differentiated
before restriction, and the intrinsic upper-screen slots can be
differentiated on the actual open chart. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenSymmetricCovDerivative
    (h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2) : ℝ :=
  (chartPartial (actualNHScreenOneForm h₁ h₂ j) x (actualNHScreenIx i)+
    chartPartial (actualNHScreenOneForm h₁ h₂ i) x (actualNHScreenIx j))/2-
      ∑ k : Fin 2,actualNHScreenChristoffel a b c x k i j*actualNHScreenOneForm h₁ h₂ k x

theorem actualNH_same_upper_radial_screen_connection_is_intrinsic_covariant
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0)
    (dh : ∀ i,DifferentiableAt ℝ (actualNHScreenOneForm h₁ h₂ i) x)
    (time : ∀ i j,chartPartial (fun z=>actualNHScreenCov a b c z i j) x 0=0)
    (rd : ∀ i j,chartPartial (fun z=>actualNHScreenCov a b c z i j) x 1=0)
    (i j : Fin 2) :
    christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x 1 (actualNHScreenIx i) (actualNHScreenIx j)=
      axisRead 1 x*actualNHScreenSymmetricCovDerivative h₁ h₂ a b c x i j := by
  rw [actualNH_true_upper_radial_screen_connection_is_radial_covariant_sym
    ellV h₁ h₂ a b c x d dh time rd i j]
  unfold actualNHScreenSymmetricCovDerivative actualNHScreenChristoffel
  have S (k l : Fin 2) : actualNHScreenInverse a b c x k l=actualNHScreenInverse a b c x l k := by
    fin_cases k <;> fin_cases l <;> rfl
  simp only [Fin.sum_univ_two]
  rw [S 0 1]
  ring

theorem actualNH_horizon_radial_derivative_of_true_upper_radial_screen_connection
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2)
    (r : axisRead 1 x=0)
    (good : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      (∀ k,DifferentiableAt ℝ (actualNHScreenOneForm h₁ h₂ k) y) ∧
      (∀ k l,chartPartial (fun z=>actualNHScreenCov a b c z k l) y 0=0) ∧
      (∀ k l,chartPartial (fun z=>actualNHScreenCov a b c z k l) y 1=0))
    (D : DifferentiableAt ℝ (fun y=>actualNHScreenSymmetricCovDerivative h₁ h₂ a b c y i j) x) :
    chartPartial (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y 1
      (actualNHScreenIx i) (actualNHScreenIx j)) x 1=
      actualNHScreenSymmetricCovDerivative h₁ h₂ a b c x i j := by
  have E : (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y 1
      (actualNHScreenIx i) (actualNHScreenIx j))=ᶠ[𝓝 x]
      (fun y=>axisRead 1 y*actualNHScreenSymmetricCovDerivative h₁ h₂ a b c y i j) := by
    filter_upwards [good] with y Y
    exact actualNH_same_upper_radial_screen_connection_is_intrinsic_covariant
      ellV h₁ h₂ a b c y Y.1 Y.2.1 Y.2.2.1 Y.2.2.2 i j
  unfold chartPartial
  rw [E.fderiv_eq]
  change chartPartial _ x 1=_
  rw [actualNH_same_written_radial_factor_partial _ _ _ D,r]
  simp

theorem actualNH_screen_christoffel_derivatives_on_actual_chart
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (k i j : Fin 2) (w : Ix4)
    (good : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      chartPartial (fun z=>actualNHScreenCov a b c z i j) y 1=0) :
    chartPartial (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y
      (actualNHScreenIx k) (actualNHScreenIx i) (actualNHScreenIx j)) x w=
      chartPartial (fun y=>actualNHScreenChristoffel a b c y k i j) x w := by
  have E : (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c) y
      (actualNHScreenIx k) (actualNHScreenIx i) (actualNHScreenIx j))=ᶠ[𝓝 x]
      (fun y=>actualNHScreenChristoffel a b c y k i j) :=
    good.mono fun y Y=>actualNH_true_screen_connection_is_exact_intrinsic ellV h₁ h₂ a b c y Y.1 k i j Y.2
  unfold chartPartial
  rw [E.fderiv_eq]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_upper_radial_screen_connection_is_intrinsic_covariant
#print axioms EMClassification.Tod4.actualNH_horizon_radial_derivative_of_true_upper_radial_screen_connection
#print axioms EMClassification.Tod4.actualNH_screen_christoffel_derivatives_on_actual_chart