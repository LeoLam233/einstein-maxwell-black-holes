import TOD2_CORNER_GNC_ACTUAL_SAME_MAXWELL_SHEET_INITIAL_FILTRATION_R2
import TOD2_CORNER_GNC_ACTUAL_RADIAL_EINSTEIN_KILLS_SHIFT_WORD_R5

/-! The first Gaussian physical metric time words follow from the
actual totally geodesic sheet and zero contracted curvature of
its normal connection. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_original_sheet_angular_Gamma_radial_is_screen_time
    (f h₂ h₃ p q s:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (R:axisRead 1 x=0) (D:gncScreenDet (p x) (q x) (s x)≠0)
    (H₂:DifferentiableAt ℝ h₂ x) (H₃:DifferentiableAt ℝ h₃ x)
    (i j:Ix4) (I:gncScreenSlot i) (J:gncScreenSlot j) :
    let g:=gncActualRadialMetric f h₂ h₃ p q s
    christoffel g x 1 i j= -(gncActualTimePartial (fun z=>g z i j) x)/2 := by
  intro g
  have Inv : (g x)⁻¹=gncInvMat 0 0 0 (p x) (q x) (s x) := by
    unfold g gncActualRadialMetric gncWrittenMetric
    dsimp only
    simp only [R,zero_mul]
    exact gnc_true_matrix_inverse _ _ _ _ _ _ D
  have C₁ : chartPartial (fun z=>g z 0 j) x i=0 := by
    rcases J with rfl|rfl <;>
      change chartPartial (fun z=>axisRead 1 z*_) x i=0
    · rw [gnc_actual_radial_factor_first h₂ x R H₂ i]
      rcases I with rfl|rfl <;> norm_num
    · rw [gnc_actual_radial_factor_first h₃ x R H₃ i]
      rcases I with rfl|rfl <;> norm_num
  have C₂ : chartPartial (fun z=>g z 0 i) x j=0 := by
    rcases I with rfl|rfl <;>
      change chartPartial (fun z=>axisRead 1 z*_) x j=0
    · rw [gnc_actual_radial_factor_first h₂ x R H₂ j]
      rcases J with rfl|rfl <;> norm_num
    · rw [gnc_actual_radial_factor_first h₃ x R H₃ j]
      rcases J with rfl|rfl <;> norm_num
  unfold christoffel gncActualTimePartial
  rw [Inv]
  simp [Fin.sum_univ_four,gncInvMat,C₁,C₂,add_comm]

theorem gnc_actual_same_sheet_normal_connection_time_zero
    (O:Set SpaceTimeModel) (o:IsOpen O) (κ:ℝ)
    (h ηv ηa:SpaceTimeModel→ℝ) (H:ContDiffOn ℝ ∞ h O)
    (Sv:∀x∈O,DifferentiableAt ℝ ηv x) (Sa:∀x∈O,DifferentiableAt ℝ ηa x)
    (i:Ix4) (I:i≠1)
    (base:∀x∈O,axisRead 1 x=0→ηv x=κ)
    (shift:∀x∈O,axisRead 1 x=0→h x= -2*ηa x)
    (closed:∀x∈O,axisRead 1 x=0→chartPartial ηa x 0-chartPartial ηv x i=0) :
    gncActualTimeFlatOrder O 1 h := by
  refine gnc_actual_time_flat_first_order_of_same_sheet O h H ?_
  intro x X R
  let v:=fun z=>ηv z-κ
  have vd : DifferentiableAt ℝ v x := (Sv x X).sub (differentiableAt_const κ)
  have Dv : chartPartial v x i=0 :=
    gnc_actual_sheet_tangential_derivative_of_zero v O o x X R i I vd
      (fun z Zr r=>sub_eq_zero.mpr (base z Zr r))
  have Dx := (Sv x X).hasFDerivAt.sub (hasFDerivAt_const (c:=κ) x)
  have va : chartPartial ηv x i=0 := by
    unfold chartPartial at *
    change HasFDerivAt v _ x at Dx
    rwa [Dx.fderiv,sub_zero] at Dv
  have ea : chartPartial ηa x 0=0 := by have L:=closed x X R; rwa [va,sub_zero] at L
  let w:=fun z=>h z+2*ηa z
  have Hd := ((H x X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have W := Hd.hasFDerivAt.add ((Sa x X).hasFDerivAt.const_mul 2)
  change HasFDerivAt w _ x at W
  have D := gnc_actual_sheet_tangential_derivative_of_zero w O o x X R 0 (by decide) W.differentiableAt
    (fun z Zr r=>by unfold w;rw [shift z Zr r];ring)
  change chartPartial h x 0=0
  unfold chartPartial at *
  rw [W.fderiv,add_apply] at D
  simpa only [smul_apply,smul_eq_mul,ea,mul_zero,add_zero] using D

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_original_sheet_angular_Gamma_radial_is_screen_time
#print axioms EMClassification.WedgeEdge.gnc_actual_same_sheet_normal_connection_time_zero

