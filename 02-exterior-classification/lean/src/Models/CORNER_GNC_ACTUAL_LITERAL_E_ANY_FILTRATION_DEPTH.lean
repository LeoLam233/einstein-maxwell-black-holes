import TOD2_CORNER_GNC_ACTUAL_LAST_MAXWELL_E_ADVANCE_R3
import TOD2_CORNER_GNC_ACTUAL_CUT_STAR_TIME_ORDER_R3
import TOD2_CORNER_GNC_ACTUAL_MAXWELL_RAW_Y_TRANSPORT_R3
import TOD2_CORNER_GNC_ACTUAL_SAME_COMPLEX_NATIVE_Y_R3

/-! The last Maxwell E word is advanced by the original null-frame
identity. The (r,J) term only needs one fewer radial time
jet. The physical corrected E is not confused with the
coordinate E used in the original closed row. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_last_Maxwell_literal_E_word_any_depth
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (E B J₂ J₃:SpaceTimeModel→ℂ) (c a₂ a₃:SpaceTimeModel→ℝ)
    (CT:gncActualTimeFlatOrder O (n+1) c)
    (A₂:gncActualTimeFlatOrder O n a₂) (A₃:gncActualTimeFlatOrder O n a₃)
    (BT:gncActualComplexTimeFlatOrder O (n+1) B)
    (J₂t:gncActualComplexTimeFlatOrder O n J₂)
    (J₃t:gncActualComplexTimeFlatOrder O n J₃)
    (Eq:∀z∈O,E z=Complex.I*(c z:ℂ)*B z+
      ((axisRead 1 z*a₂ z:ℝ):ℂ)*J₂ z+((axisRead 1 z*a₃ z:ℝ):ℂ)*J₃ z) :
    gncActualComplexTimeFlatOrder O (n+1) E := by
  have R (a f:SpaceTimeModel→ℝ)
      (A:gncActualTimeFlatOrder O n a) (F:gncActualTimeFlatOrder O n f) :
      gncActualTimeFlatOrder O (n+1) (fun z=>axisRead 1 z*(a z*f z)) :=
    gnc_actual_time_flat_radial_factor O o n _ (gnc_actual_time_flat_mul _ _ O o n A F)
  let U := fun z=>c z*(B z).im
  let V := fun z=>c z*(B z).re
  have Uc := gnc_actual_time_flat_mul _ _ O o (n+1) CT BT.2
  have Vc := gnc_actual_time_flat_mul _ _ O o (n+1) CT BT.1
  have Uneg : gncActualTimeFlatOrder O (n+1) (fun z=> -U z) := by
    simpa only [zero_sub] using gnc_actual_time_flat_sub (fun _=>0) U O o (n+1)
      (gnc_actual_time_flat_const O (n+1) 0) Uc
  refine ⟨gnc_actual_time_flat_congr_open O o (n+1) _ _ ?_
      (gnc_actual_time_flat_add _ _ O o (n+1)
        (gnc_actual_time_flat_add _ _ O o (n+1) Uneg (R a₂ _ A₂ J₂t.1)) (R a₃ _ A₃ J₃t.1)),
    gnc_actual_time_flat_congr_open O o (n+1) _ _ ?_
      (gnc_actual_time_flat_add _ _ O o (n+1)
        (gnc_actual_time_flat_add _ _ O o (n+1) Vc (R a₂ _ A₂ J₂t.2)) (R a₃ _ A₃ J₃t.2))⟩
  · intro z hz
    change (E z).re=_
    rw [Eq z hz]
    simp [U,Complex.add_re,Complex.mul_re,Complex.mul_im]
    ring
  · intro z hz
    change (E z).im=_
    rw [Eq z hz]
    simp [Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_last_Maxwell_literal_E_word_any_depth
