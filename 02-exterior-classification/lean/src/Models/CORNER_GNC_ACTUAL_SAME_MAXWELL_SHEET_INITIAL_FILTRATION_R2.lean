import TOD2_CORNER_GNC_ACTUAL_MAXWELL_SCREEN_ADVANCE_AFTER_PERIOD_R2
import TOD2_CORNER_GNC_ACTUAL_LAST_MAXWELL_E_PHYSICAL_ANY_DEPTH

/-! The zeroth induction stage uses actual sheet null contraction
and the ordinary time component of d(F+i⋆F), not an imposed
first Maxwell time jet. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_time_flat_zero_order_of_smooth
    (O:Set SpaceTimeModel) (u:SpaceTimeModel→ℝ) (S:ContDiffOn ℝ ∞ u O) :
    gncActualTimeFlatOrder O 0 u := ⟨S,fun _ _ _ i I=>by omega⟩

theorem gnc_actual_time_flat_first_order_of_same_sheet
    (O:Set SpaceTimeModel) (u:SpaceTimeModel→ℝ) (S:ContDiffOn ℝ ∞ u O)
    (T:∀x∈O,axisRead 1 x=0→gncActualTimePartial u x=0) :
    gncActualTimeFlatOrder O 1 u := by
  refine ⟨S,?_⟩
  intro x X R i I
  have K : i=0 := by omega
  subst i
  exact T x X R

theorem gnc_actual_same_complex_Maxwell_v_curl_screen
    (L:ℂ→L[ℝ]ℝ) (Z:SpaceTimeModel→Two) (x:SpaceTimeModel) (a b:Ix4)
    (A:∀ᶠ y in 𝓝 x,skew (Z y))
    (D:∀i j,DifferentiableAt ℝ (fun y=>Z y i j) x)
    (C:dTwo (dChartTwo Z x)=0) :
    gncActualTimePartial (fun y=>L (Z y a b)) x=
      chartPartial (fun y=>L (Z y 0 b)) x a-chartPartial (fun y=>L (Z y 0 a)) x b := by
  have H := congrFun (congrFun (congrFun C 0) a) b
  change dSlot (fun y=>Z y a b) x 0+dSlot (fun y=>Z y b 0) x a+
    dSlot (fun y=>Z y 0 a) x b=0 at H
  rw [gnc_closed_actual_skew_derivative Z x A b 0 a (D 0 b)] at H
  unfold gncActualTimePartial
  rw [gnc_actual_real_read_of_complex_chart_derivative L _ _ (D a b),
    gnc_actual_real_read_of_complex_chart_derivative L _ _ (D 0 b),
    gnc_actual_real_read_of_complex_chart_derivative L _ _ (D 0 a),←map_sub]
  apply congrArg L
  linear_combination H

set_option maxHeartbeats 1500000 in
theorem gnc_actual_original_initial_Maxwell_screen_from_same_closed_null_sheet
    (Z:SpaceTimeModel→Two) (O:Set SpaceTimeModel) (o:IsOpen O)
    (S:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>Z z i j) O)
    (A:∀x∈O,skew (Z x)) (C:∀x∈O,dTwo (dChartTwo Z x)=0)
    (X0:∀x∈O,axisRead 1 x=0→∀i:Fin 2,Z x 0 (gncOriginalScreenAxis i)=0) :
    (∀i:Fin 2,gncActualComplexTimeFlatOrder O 0 (fun z=>Z z 1 (gncOriginalScreenAxis i))) ∧
    (∀i:Fin 2,gncActualComplexTimeFlatOrder O 1 (fun z=>Z z 0 (gncOriginalScreenAxis i))) ∧
    ∀i j:Fin 2,gncActualComplexTimeFlatOrder O 1
      (fun z=>Z z (gncOriginalScreenAxis i) (gncOriginalScreenAxis j)) := by
  let a:=gncOriginalScreenAxis
  have V (L:ℂ→L[ℝ]ℝ) (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>L (Z z i j)) O :=
    L.contDiff.contDiffOn.comp (S i j) (mapsTo_univ _ _)
  have D (L:ℂ→L[ℝ]ℝ) (i:Fin 2) (x:SpaceTimeModel) (X:x∈O) (R:axisRead 1 x=0) (j:Ix4) (J:j≠1) :
      chartPartial (fun w=>L (Z w 0 (a i))) x j=0 := by
    have H := ((V L 0 (a i) x X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
    exact gnc_actual_sheet_tangential_derivative_of_zero _ O o x X R j J H
      (fun z Zr r=>by rw [X0 z Zr r i,map_zero])
  have X (L:ℂ→L[ℝ]ℝ) (i:Fin 2) : gncActualTimeFlatOrder O 1 (fun z=>L (Z z 0 (a i))) :=
    gnc_actual_time_flat_first_order_of_same_sheet O _ (V L 0 (a i))
      (fun x X R=>D L i x X R 0 (by decide))
  have B (L:ℂ→L[ℝ]ℝ) (i j:Fin 2) : gncActualTimeFlatOrder O 1 (fun z=>L (Z z (a i) (a j))) := by
    refine gnc_actual_time_flat_first_order_of_same_sheet O _ (V L (a i) (a j)) ?_
    intro x X R
    have Sk : ∀ᶠ z in 𝓝 x,skew (Z z) :=
      (show ∀ᶠz in 𝓝 x,z∈O from o.mem_nhds X).mono A
    have D' (i j:Ix4) : DifferentiableAt ℝ (fun z=>Z z i j) x :=
      ((S i j x X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
    rw [gnc_actual_same_complex_Maxwell_v_curl_screen L Z x (a i) (a j) Sk D' (C x X),
      D L j x X R (a i) (gnc_original_screen_axis_ne_radial i),
      D L i x X R (a j) (gnc_original_screen_axis_ne_radial j),sub_zero]
  exact ⟨fun i=>⟨gnc_actual_time_flat_zero_order_of_smooth O _ (V Complex.reCLM 1 (a i)),
                gnc_actual_time_flat_zero_order_of_smooth O _ (V Complex.imCLM 1 (a i))⟩,
    fun i=>⟨X Complex.reCLM i,X Complex.imCLM i⟩,fun i j=>⟨B Complex.reCLM i j,B Complex.imCLM i j⟩⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_same_complex_Maxwell_v_curl_screen
#print axioms EMClassification.WedgeEdge.gnc_actual_original_initial_Maxwell_screen_from_same_closed_null_sheet

