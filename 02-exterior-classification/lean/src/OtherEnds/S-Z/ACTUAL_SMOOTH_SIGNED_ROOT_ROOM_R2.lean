import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
import TOD6_OTHER_END_ACTUAL_CENTER_PRESSURE_VERTICAL_POSITIVE_WINDOW
import TOD6_OTHER_END_ACTUAL_ORIGINAL_AXIS_ROOT_SLOPE_R3
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- One written original signed constraint with positive vertical pressure
supplies an actual root on a genuine product. First choose a vertical
buffer, then shrink only horizontally, so that the root stays inside. -/
theorem other_end_actual_signed_smooth_constraint_writes_root_room
    (D : LabelPlane × ℝ → ℝ)
    (h0 : D (0,0) = 0) (hD : ContDiffAt ℝ ∞ D (0,0))
    (hDer : ∀ᶠ q in 𝓝 ((0:LabelPlane),(0:ℝ)), DifferentiableAt ℝ D q)
    (hPos : 0 < fderiv ℝ D (0,0) (0,1)) :
    ∃ s : LabelPlane → ℝ, s 0 = 0 ∧ ContDiffAt ℝ ∞ s 0 ∧
      (∀ w : LabelPlane, fderiv ℝ s 0 w = -fderiv ℝ D (0,0) (w,0) / fderiv ℝ D (0,0) (0,1)) ∧
      ∃ R > 0, ∀ ρ ∈ Ioc (0:ℝ) R, ∃ r > 0,
        ∀ y ∈ ball 0 r, s y ∈ Ioo (-ρ) ρ ∧ D (y,s y) = 0 ∧
          StrictMonoOn (fun z => D (y,z)) (Ioo (-ρ) ρ) := by
  obtain ⟨s,hs,hSc,hZero,hSlope⟩ :=
    other_end_actual_original_axis_root_has_same_slope D 0 0 h0 hD hPos
  obtain ⟨R,hR,hV⟩ :=
    other_end_actual_center_pressure_yields_vertical_positive_window D 0 0 hD hDer hPos
  refine ⟨s,hs,hSc,hSlope,R/2,half_pos hR,?_⟩
  intro ρ hρ
  have hN : ∀ᶠ y in 𝓝 (0:LabelPlane), s y ∈ Ioo (-ρ) ρ := by
    apply hSc.continuousAt
    rw [hs]
    exact Ioo_mem_nhds (neg_lt_zero.mpr hρ.1) hρ.1
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hN.and (hZero.and (ball_mem_nhds (0:LabelPlane) hR)))
  refine ⟨r,hr,fun y hy => ?_⟩
  obtain ⟨hSy,hZ,hyR⟩ := hB hy
  refine ⟨hSy,hZ,?_⟩
  have hAll : ∀ t ∈ Ioo (-ρ) ρ, ∃ v > 0, HasDerivAt (fun z => D (y,z)) v t := by
    intro t ht
    apply hV y hyR t
    exact ⟨by linarith only [ht.1,hρ.2],by linarith only [ht.2,hρ.2]⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro t ht
    obtain ⟨_,_,h⟩ := hAll t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    obtain ⟨v,hv,h⟩ := hAll t ht
    rwa [h.deriv]

end
end EMClassification
#print axioms EMClassification.other_end_actual_signed_smooth_constraint_writes_root_room
