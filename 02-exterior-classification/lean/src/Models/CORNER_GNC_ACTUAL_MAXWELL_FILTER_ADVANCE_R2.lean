import TOD2_CORNER_GNC_ACTUAL_MAXWELL_RAW_Y_TRANSPORT_R3
import TOD2_CORNER_GNC_ACTUAL_SAME_FARADAY_SCREEN_SLOTS_R2

/-! After the signed periodic cancellation, the same Maxwell closure
advances the X and B filtrations. In the proof the tangential
derivative of a zero *sheet germ*, not a zero value, is used. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_Maxwell_X_B_advance_from_true_radial_J_zero
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (X B J₁ J₂ E:SpaceTimeModel→ℝ) (a b:Ix4) (ar:a≠1) (br:b≠1)
    (XT:gncActualTimeFlatOrder O (n+1) X) (BT:gncActualTimeFlatOrder O (n+1) B)
    (J₁T:gncActualTimeFlatOrder O n J₁) (J₂T:gncActualTimeFlatOrder O n J₂)
    (ET:gncActualTimeFlatOrder O (n+1) E)
    (J₁z:∀ z∈O,axisRead 1 z=0→gncActualDotJet n J₁ z=0)
    (J₂z:∀ z∈O,axisRead 1 z=0→gncActualDotJet n J₂ z=0)
    (C₁:∀z∈O,chartPartial X z 1=gncActualTimePartial J₁ z+chartPartial E z a)
    (C₂:∀z∈O,chartPartial B z 1=chartPartial J₂ z a-chartPartial J₁ z b) :
    gncActualTimeFlatOrder O (n+1) J₁ ∧ gncActualTimeFlatOrder O (n+1) J₂ ∧
      gncActualTimeFlatOrder O (n+2) X ∧ gncActualTimeFlatOrder O (n+2) B := by
  have J₁' : gncActualTimeFlatOrder O (n+1) J₁ :=
    ⟨J₁T.1,gnc_actual_real_sheet_filtration_extend_one _ _ n J₁T.2 J₁z⟩
  have J₂' : gncActualTimeFlatOrder O (n+1) J₂ :=
    ⟨J₂T.1,gnc_actual_real_sheet_filtration_extend_one _ _ n J₂T.2 J₂z⟩
  refine ⟨J₁',J₂',⟨XT.1,?_⟩,⟨BT.1,?_⟩⟩
  · apply gnc_actual_real_sheet_filtration_extend_one _ _ (n+1) XT.2
    intro x hx r
    have R := gnc_actual_Maxwell_raw_time_radial_from_closed_row X J₁ E O o n a ar x hx r XT.1 J₁T.1 ET C₁
    have JD : DifferentiableAt ℝ (gncActualDotJet n J₁) x :=
      ((gnc_actual_radial_word_smoothOn _ O o
        (gnc_actual_smooth_partial_on_open J₁ O o J₁T.1 0) n x hx).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)
    exact R.trans (gnc_actual_sheet_tangential_derivative_of_zero _ O o x hx r 0 (by decide) JD J₁z)
  · apply gnc_actual_real_sheet_filtration_extend_one _ _ (n+1) BT.2
    intro x hx r
    have B0 : gncActualDotJet (n+1) B x=gncActualDotJet n (fun z=>chartPartial B z 1) x := by
      change chartPartial (gncActualDotJet n B) x 1=_
      exact (gnc_actual_dot_jet_commutes_actual_partial B O o BT.1 n 1 x hx).symm
    have E := gnc_actual_dot_jet_congr _ _ O o C₂ n x hx
    have T := gnc_actual_time_flat_sub _ _ O o (n+1)
      (gnc_actual_time_flat_coordinate_derivative J₂ O o (n+1) a J₂' (n+1) (by simp [ar]))
      (gnc_actual_time_flat_coordinate_derivative J₁ O o (n+1) b J₁' (n+1) (by simp [br]))
    exact B0.trans (E.trans (T.2 x hx r n (by omega)))

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_Maxwell_X_B_advance_from_true_radial_J_zero
