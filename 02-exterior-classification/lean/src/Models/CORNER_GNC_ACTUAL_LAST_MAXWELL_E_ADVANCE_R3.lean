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

def gncActualComplexTimeFlatOrder (O:Set SpaceTimeModel) (n:ℕ)
    (F:SpaceTimeModel→ℂ) : Prop :=
  gncActualTimeFlatOrder O n (fun x=>(F x).re) ∧
      gncActualTimeFlatOrder O n (fun x=>(F x).im)

theorem gnc_actual_time_flat_congr_open
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (f g:SpaceTimeModel→ℝ)
    (E:EqOn f g O) (H:gncActualTimeFlatOrder O n g) :
    gncActualTimeFlatOrder O n f := by
  refine ⟨H.1.congr E,fun x hx hr i I=>?_⟩
  change gncActualDotJet i f x=0
  rw [gnc_actual_dot_jet_congr f g O o E i x hx]
  exact H.2 x hx hr i I

theorem gnc_actual_last_Maxwell_literal_E_word
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (E B J₂ J₃:SpaceTimeModel→ℂ) (c a₂ a₃:SpaceTimeModel→ℝ)
    (CT:gncActualTimeFlatOrder O (n+2) c)
    (A₂:gncActualTimeFlatOrder O (n+1) a₂) (A₃:gncActualTimeFlatOrder O (n+1) a₃)
    (BT:gncActualComplexTimeFlatOrder O (n+2) B)
    (J₂t:gncActualComplexTimeFlatOrder O (n+1) J₂)
    (J₃t:gncActualComplexTimeFlatOrder O (n+1) J₃)
    (Eq:∀z∈O,E z=Complex.I*(c z:ℂ)*B z+
      ((axisRead 1 z*a₂ z:ℝ):ℂ)*J₂ z+((axisRead 1 z*a₃ z:ℝ):ℂ)*J₃ z) :
    gncActualComplexTimeFlatOrder O (n+2) E := by
  have R (a f:SpaceTimeModel→ℝ)
      (A:gncActualTimeFlatOrder O (n+1) a) (F:gncActualTimeFlatOrder O (n+1) f) :
      gncActualTimeFlatOrder O (n+2) (fun z=>axisRead 1 z*(a z*f z)) :=
    gnc_actual_time_flat_radial_factor O o (n+1) _ (gnc_actual_time_flat_mul _ _ O o (n+1) A F)
  let U := fun z=>c z*(B z).im
  let V := fun z=>c z*(B z).re
  have Uc := gnc_actual_time_flat_mul _ _ O o (n+2) CT BT.2
  have Vc := gnc_actual_time_flat_mul _ _ O o (n+2) CT BT.1
  have Uneg : gncActualTimeFlatOrder O (n+2) (fun z=> -U z) := by
    simpa only [zero_sub] using gnc_actual_time_flat_sub (fun _=>0) U O o (n+2)
      (gnc_actual_time_flat_const O (n+2) 0) Uc
  refine ⟨gnc_actual_time_flat_congr_open O o (n+2) _ _ ?_
      (gnc_actual_time_flat_add _ _ O o (n+2)
        (gnc_actual_time_flat_add _ _ O o (n+2) Uneg (R a₂ _ A₂ J₂t.1)) (R a₃ _ A₃ J₃t.1)),
    gnc_actual_time_flat_congr_open O o (n+2) _ _ ?_
      (gnc_actual_time_flat_add _ _ O o (n+2)
        (gnc_actual_time_flat_add _ _ O o (n+2) Vc (R a₂ _ A₂ J₂t.2)) (R a₃ _ A₃ J₃t.2))⟩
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
#print axioms EMClassification.WedgeEdge.gnc_actual_last_Maxwell_literal_E_word
