import TOD2_CORNER_GNC_ACTUAL_MAXWELL_DOT_JET_PRODUCT_R2
import TOD2_CORNER_GNC_ACTUAL_RADIAL_EINSTEIN_KILLS_SHIFT_WORD_R5

/-! Raw (not divided by factorial) first time-radial
Maxwell words. Before the complex splitting, the precise
principal transport is D_v DotJet_n J + (n+1)κ DotJet_n J.
The induction sees the genuine closed-form coordinate rows. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_dot_jet_congr
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (E:EqOn f g O)
    (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) : gncActualDotJet n f x=gncActualDotJet n g x := by
  apply gnc_actual_radial_words_congr_on_open _ _ O o _ n hx
  intro z hz
  have H : f=ᶠ[𝓝 z] g := (show ∀ᶠy in 𝓝 z,y∈O from o.mem_nhds hz).mono (fun y hy=>E hy)
  unfold gncActualTimePartial chartPartial
  rw [H.fderiv_eq]

theorem gnc_actual_dot_jet_commutes_actual_partial
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (n:ℕ) (j:Ix4) (x:SpaceTimeModel) (hx:x∈O) :
    gncActualDotJet n (fun z=>chartPartial f z j) x=chartPartial (gncActualDotJet n f) x j := by
  have E : EqOn (gncActualTimePartial (fun z=>chartPartial f z j))
      (fun z=>chartPartial (gncActualTimePartial f) z j) O := by
    intro z hz
    exact actual_scalarChartPartial_second_symm f z
      ((F.contDiffAt (o.mem_nhds hz)).of_le (by simp)) 0 j
  unfold gncActualDotJet
  exact (gnc_actual_radial_words_congr_on_open _ _ O o E n hx).trans
    (gnc_actual_radial_word_commutes_with_coordinate_derivative (gncActualTimePartial f) O o
      (gnc_actual_smooth_partial_on_open _ O o F 0) n j hx).symm

theorem gnc_actual_dot_jet_radial_position
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) (X:axisRead 1 x=0) :
    gncActualDotJet (n+1) (fun z=>axisRead 1 z*f z) x=(n+1:ℕ)*gncActualDotJet n f x := by
  have E : EqOn (gncActualTimePartial (fun z=>axisRead 1 z*f z))
      (fun z=>axisRead 1 z*gncActualTimePartial f z) O := by
    intro z hz
    exact gnc_actual_first_time_partial_of_r_factor f z
      ((F.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
  unfold gncActualDotJet
  exact (gnc_actual_radial_words_congr_on_open _ _ O o E (n+1) hx).trans
    (gnc_actual_sheet_radial_position_raises_word_one _ O o
      (gnc_actual_smooth_partial_on_open _ O o F 0) n x hx X)

theorem gnc_actual_Maxwell_raw_time_radial_from_closed_row
    (X J E:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (n:ℕ) (a:Ix4) (ar:a≠1) (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0)
    (XS:ContDiffOn ℝ ∞ X O) (JS:ContDiffOn ℝ ∞ J O)
    (Et:gncActualTimeFlatOrder O (n+1) E)
    (closed:∀z∈O,chartPartial X z 1=gncActualTimePartial J z+chartPartial E z a) :
    gncActualDotJet (n+1) X x=chartPartial (gncActualDotJet n J) x 0 := by
  have E0 : gncActualTimeFlatOrder O (n+1) (fun z=>chartPartial E z a) :=
    gnc_actual_time_flat_coordinate_derivative E O o (n+1) a Et (n+1) (by simp [ar])
  have B : gncActualDotJet n (fun z=>chartPartial E z a) x=0 :=
    E0.2 x hx x0 n (by omega)
  calc
    _=gncActualDotJet n (fun z=>chartPartial X z 1) x := by
      change gncActualRealRadialWord (n+1) (gncActualTimePartial X) x=_
      rw [show gncActualRealRadialWord (n+1) (gncActualTimePartial X) x=
        chartPartial (gncActualDotJet n X) x 1 from rfl]
      exact (gnc_actual_dot_jet_commutes_actual_partial X O o XS n 1 x hx).symm
    _=gncActualDotJet n (fun z=>gncActualTimePartial J z+chartPartial E z a) x :=
      gnc_actual_dot_jet_congr _ _ O o (fun z hz=>closed z hz) n x hx
    _=gncActualDotJet n (gncActualTimePartial J) x+0 := by
      exact (gnc_actual_dot_jet_add (gncActualTimePartial J) (fun z=>chartPartial E z a) O o
        (gnc_actual_smooth_partial_on_open _ O o JS 0) E0.1 n x hx).trans (congrArg (_+·) B)
    _=_ := by
      rw [add_zero]
      exact gnc_actual_dot_jet_commutes_actual_partial J O o JS n 0 x hx

theorem gnc_actual_Maxwell_raw_Y_transport
    (X J Y E L:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (n:ℕ) (κ:ℝ) (a:Ix4) (ar:a≠1) (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0)
    (XS:ContDiffOn ℝ ∞ X O) (Jt:gncActualTimeFlatOrder O n J)
    (Et:gncActualTimeFlatOrder O (n+1) E) (Lt:gncActualTimeFlatOrder O (n+2) L)
    (closed:∀z∈O,chartPartial X z 1=gncActualTimePartial J z+chartPartial E z a)
    (same:∀z∈O,Y z=X z+(axisRead 1 z*(κ*J z)+L z)) :
    gncActualDotJet (n+1) Y x=
      chartPartial (gncActualDotJet n J) x 0+(n+1:ℕ)*κ*gncActualDotJet n J x := by
  have M := gnc_actual_Maxwell_raw_time_radial_from_closed_row X J E O o n a ar x hx x0 XS Jt.1 Et closed
  have HS : ContDiffOn ℝ ∞ (fun z=>κ*J z) O := contDiffOn_const.mul Jt.1
  let rJ := fun z=>axisRead 1 z*(κ*J z)
  have RS : ContDiffOn ℝ ∞ rJ O := ((axisRead 1).contDiff.contDiffOn).mul HS
  have B : gncActualDotJet (n+1) L x=0 := Lt.2 x hx x0 (n+1) (by omega)
  rw [gnc_actual_dot_jet_congr Y (fun z=>X z+(rJ z+L z)) O o
    (fun z hz=>same z hz) (n+1) x hx,
    gnc_actual_dot_jet_add _ _ O o XS (RS.add Lt.1) (n+1) x hx,
    gnc_actual_dot_jet_add rJ L O o RS Lt.1 (n+1) x hx,M,B,add_zero]
  rw [show gncActualDotJet (n+1) rJ x=(n+1:ℕ)*gncActualDotJet n (fun z=>κ*J z) x from
    gnc_actual_dot_jet_radial_position _ O o HS n x hx x0,
    gnc_actual_dot_jet_mul_stationary_screen _ _ O o n (gnc_actual_time_flat_const O (n+1) κ) Jt x hx x0]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_Maxwell_raw_time_radial_from_closed_row
#print axioms EMClassification.WedgeEdge.gnc_actual_Maxwell_raw_Y_transport
