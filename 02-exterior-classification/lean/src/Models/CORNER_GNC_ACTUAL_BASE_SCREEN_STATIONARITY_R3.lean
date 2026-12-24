import TOD2_CORNER_GNC_ACTUAL_SHEET_NONAFFINITY_R5
import TOD2_CORNER_GNC_ACTUAL_LEADING_RICCI_CONNECTION_ROWS_R3

/-! C30R L2093: already-known original total geodesicity forces
the genuine lowest angular Taylor coefficient γ₀ to be constant
in the generator coordinate v. No Killing condition is assumed. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
noncomputable section
set_option autoImplicit false

theorem gnc_actual_sheet_angular_radial_connection_is_time_screen_derivative
    (f h₁ h₂ γ₁₁ γ₁₂ γ₂₂:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (hx:axisRead 1 x=0) (d₁:DifferentiableAt ℝ h₁ x) (d₂:DifferentiableAt ℝ h₂ x)
    (S:gncScreenDet (γ₁₁ x) (γ₁₂ x) (γ₂₂ x)≠0)
    (i j:GIx) (hi:i=2∨i=3) (hj:j=2∨j=3) :
    let g := gncActualRadialMetric f h₁ h₂ γ₁₁ γ₁₂ γ₂₂
    christoffel g x 1 i j= -(chartPartial (fun z=>g z i j) x 0)/2 := by
  let a := fun z=>axisRead 1 z*f z
  let b := fun z=>axisRead 1 z*h₁ z
  let c := fun z=>axisRead 1 z*h₂ z
  let g := gncWrittenMetric a b c γ₁₁ γ₁₂ γ₂₂
  have hI : (g x)⁻¹=gncInvMat (a x) (b x) (c x) (γ₁₁ x) (γ₁₂ x) (γ₂₂ x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ S
  have A : a x=0 := by simp [a,hx]
  have B : b x=0 := by simp [b,hx]
  have C : c x=0 := by simp [c,hx]
  have ir : ((g x)⁻¹) 1 1=0 ∧ ((g x)⁻¹) 1 2=0 ∧ ((g x)⁻¹) 1 3=0 := by
    rw [hI,A,B,C]
    simp [gncInvMat]
  have slot (u v:GIx) (hu:u=2∨u=3) (hv:v=2∨v=3) :
      chartPartial (fun z=>g z 0 u) x v=0 := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (gnc_actual_radial_factor_first h₁ x hx d₁ 2).trans (by simp)
    · exact (gnc_actual_radial_factor_first h₁ x hx d₁ 3).trans (by simp)
    · exact (gnc_actual_radial_factor_first h₂ x hx d₂ 2).trans (by simp)
    · exact (gnc_actual_radial_factor_first h₂ x hx d₂ 3).trans (by simp)
  change christoffel g x 1 i j= -(chartPartial (fun z=>g z i j) x 0)/2
  have H := gnc_written_true_upper_radial_connection a b c γ₁₁ γ₁₂ γ₂₂ x S i j
  change christoffel g x 1 i j=
    (gncActualConnectionLowerTerm g x 0 i j-((g x)⁻¹) 1 1*chartPartial (fun z=>g z i j) x 1+
      ((g x)⁻¹) 1 2*gncActualConnectionLowerTerm g x 2 i j+
      ((g x)⁻¹) 1 3*gncActualConnectionLowerTerm g x 3 i j)/2 at H
  rw [H,ir.1,ir.2.1,ir.2.2]
  unfold gncActualConnectionLowerTerm
  rw [slot j i hj hi,slot i j hi hj]
  ring

theorem gnc_original_total_geodesic_sheet_forces_actual_base_screen_stationary
    (f h₁ h₂ γ₁₁ γ₁₂ γ₂₂:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (hx:axisRead 1 x=0) (d₁:DifferentiableAt ℝ h₁ x) (d₂:DifferentiableAt ℝ h₂ x)
    (S:gncScreenDet (γ₁₁ x) (γ₁₂ x) (γ₂₂ x)≠0)
    (geodesic:∀ i j:GIx,(i=2∨i=3)→(j=2∨j=3)→
      christoffel (gncActualRadialMetric f h₁ h₂ γ₁₁ γ₁₂ γ₂₂) x 1 i j=0) :
    chartPartial γ₁₁ x 0=0 ∧ chartPartial γ₁₂ x 0=0 ∧ chartPartial γ₂₂ x 0=0 := by
  have h (i j:GIx) (hi:i=2∨i=3) (hj:j=2∨j=3) :
      chartPartial (fun z=>gncActualRadialMetric f h₁ h₂ γ₁₁ γ₁₂ γ₂₂ z i j) x 0=0 := by
    have e := gnc_actual_sheet_angular_radial_connection_is_time_screen_derivative
      f h₁ h₂ γ₁₁ γ₁₂ γ₂₂ x hx d₁ d₂ S i j hi hj
    dsimp only at e
    rw [geodesic i j hi hj] at e
    linarith only [e]
  exact ⟨h 2 2 (by decide) (by decide),h 2 3 (by decide) (by decide),h 3 3 (by decide) (by decide)⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_sheet_angular_radial_connection_is_time_screen_derivative
#print axioms EMClassification.WedgeEdge.gnc_original_total_geodesic_sheet_forces_actual_base_screen_stationary
