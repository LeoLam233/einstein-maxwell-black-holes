import TOD4_DEGENERATE_END_ACTUAL_NH_HORIZON_DERIVATIVE_ROWS

/-! The screen Ricci derivative trace does not retain any artificial
time/radial diagonal terms: exact cancellation takes place on the
true open GNC chart before angular differentiation. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_written_metric_is_symmetric
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Ix4) :
    actualNHTailMetric ellV h₁ h₂ a b c x i j=actualNHTailMetric ellV h₁ h₂ a b c x j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem actualNH_same_Christoffel_lower_slots_symmetric
    (g : Cov2) (x : SpaceTimeModel) (k i j : Ix4)
    (S : ∀ z,g z i j=g z j i) :
    christoffel g x k i j=christoffel g x k j i := by
  unfold christoffel
  rw [show (fun z=>g z i j)=(fun z=>g z j i) from funext S]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem actualNH_actual_screen_time_radial_trace_cancels_off_sheet
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0)
    (radial : ∀ i j,chartPartial (fun z=>actualNHScreenCov a b c z i j) x 1=0)
    (j : Fin 2) :
    let g := actualNHTailMetric ellV h₁ h₂ a b c
    christoffel g x 0 (actualNHScreenIx j) 0+christoffel g x 1 (actualNHScreenIx j) 1=0 := by
  intro g
  have a₀ := gnc_written_true_time_Christoffel (fun x=>axisRead 1 x*(axisRead 1 x*ellV x))
    (fun x=>axisRead 1 x*h₁ x) (fun x=>axisRead 1 x*h₂ x) a b c x d (actualNHScreenIx j) 0
  have a₁ := gnc_written_true_upper_radial_lower_radial_connection
    (fun x=>axisRead 1 x*(axisRead 1 x*ellV x))
    (fun x=>axisRead 1 x*h₁ x) (fun x=>axisRead 1 x*h₂ x) a b c x d (actualNHScreenIx j)
  change christoffel g x 0 (actualNHScreenIx j) 0=
    -chartPartial (fun z=>g z (actualNHScreenIx j) 0) x 1/2 at a₀
  change christoffel g x 1 1 (actualNHScreenIx j)=
    (chartPartial (fun z=>g z 0 (actualNHScreenIx j)) x 1+
      ((g x)⁻¹) 1 2*chartPartial (fun z=>g z (actualNHScreenIx 0) (actualNHScreenIx j)) x 1+
      ((g x)⁻¹) 1 3*chartPartial (fun z=>g z (actualNHScreenIx 1) (actualNHScreenIx j)) x 1)/2 at a₁
  rw [a₀,actualNH_same_Christoffel_lower_slots_symmetric g x 1 (actualNHScreenIx j) 1
    (fun y=>actualNH_written_metric_is_symmetric ellV h₁ h₂ a b c y _ _),a₁,
    actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c 0 j,radial 0 j,
    actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c 1 j,radial 1 j,
    show (fun z=>g z (actualNHScreenIx j) 0)=(fun z=>g z 0 (actualNHScreenIx j)) from
      funext (fun y=>actualNH_written_metric_is_symmetric ellV h₁ h₂ a b c y _ _)]
  ring

theorem actualNH_actual_screen_time_radial_derivative_trace_zero
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (j : Fin 2) (k : Ix4)
    (H : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      (∀ i j,chartPartial (fun z=>actualNHScreenCov a b c z i j) y 1=0))
    (D₀ : DifferentiableAt ℝ (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c)
      y 0 (actualNHScreenIx j) 0) x)
    (D₁ : DifferentiableAt ℝ (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c)
      y 1 (actualNHScreenIx j) 1) x) :
    chartPartial (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c)
       y 0 (actualNHScreenIx j) 0) x k+
    chartPartial (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c)
       y 1 (actualNHScreenIx j) 1) x k=0 := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  let F := fun y=>christoffel g y 0 (actualNHScreenIx j) 0
  let G := fun y=>christoffel g y 1 (actualNHScreenIx j) 1
  have E : (fun y=>F y+G y)=ᶠ[𝓝 x](fun _=>0) := H.mono (fun y Y=>
    actualNH_actual_screen_time_radial_trace_cancels_off_sheet ellV h₁ h₂ a b c y Y.1 Y.2 j)
  have H' := congrArg (fun z : SpaceTimeModel→L[ℝ]ℝ=>z (eAxis k)) E.fderiv_eq
  rw [(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,_root_.zero_apply] at H'
  change chartPartial F x k+chartPartial G x k=0
  rw [fderiv_fun_add D₀ D₁,_root_.add_apply] at H'
  exact H'

theorem actualNH_actual_upper_time_screen_is_zero_off_sheet
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0)
    (i j : Fin 2) (R : chartPartial (fun z=>actualNHScreenCov a b c z i j) x 1=0) :
    christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x 0
      (actualNHScreenIx i) (actualNHScreenIx j)=0 := by
  have H := gnc_written_true_time_Christoffel (fun x=>axisRead 1 x*(axisRead 1 x*ellV x))
    (fun x=>axisRead 1 x*h₁ x) (fun x=>axisRead 1 x*h₂ x) a b c x d
    (actualNHScreenIx i) (actualNHScreenIx j)
  change christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x 0 (actualNHScreenIx i) (actualNHScreenIx j)=
    -chartPartial (fun z=>actualNHTailMetric ellV h₁ h₂ a b c z (actualNHScreenIx i) (actualNHScreenIx j)) x 1/2 at H
  rw [H,actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c i j,R,neg_zero,zero_div]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_written_metric_is_symmetric
#print axioms EMClassification.Tod4.actualNH_same_Christoffel_lower_slots_symmetric
#print axioms EMClassification.Tod4.actualNH_actual_screen_time_radial_trace_cancels_off_sheet
#print axioms EMClassification.Tod4.actualNH_actual_screen_time_radial_derivative_trace_zero
#print axioms EMClassification.Tod4.actualNH_actual_upper_time_screen_is_zero_off_sheet