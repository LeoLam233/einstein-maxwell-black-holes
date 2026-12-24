import TOD2_CORNER_GNC_ACTUAL_TANGENTIAL_SHEET_FILTRATION_R2
import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_PRINCIPAL_REDUCTION_R2

/-! The genuine sheet filtration is closed under smooth linear
combinations; a smooth coefficient of order zero costs no jet. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive EMClassification.KNConverse
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_real_radial_word_add
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O) (n:ℕ) :
    EqOn (gncActualRealRadialWord n (fun z=>f z+g z))
      (fun z=>gncActualRealRadialWord n f z+gncActualRealRadialWord n g z) O := by
  induction n with
  | zero =>
    intro x hx
    rfl
  | succ n ih =>
    intro x hx
    have E : (gncActualRealRadialWord n (fun z=>f z+g z))=ᶠ[𝓝 x]
        (fun z=>gncActualRealRadialWord n f z+gncActualRealRadialWord n g z) :=
      (show ∀ᶠ z in 𝓝 x,z∈O from o.mem_nhds hx).mono fun z hz=>ih hz
    change chartPartial _ x 1=chartPartial _ x 1+chartPartial _ x 1
    have H : chartPartial (gncActualRealRadialWord n (fun z=>f z+g z)) x 1=
      chartPartial (fun z=>gncActualRealRadialWord n f z+gncActualRealRadialWord n g z) x 1 := by
      unfold chartPartial
      rw [E.fderiv_eq]
    rw [H]
    have Fd := ((gnc_actual_radial_word_smoothOn f O o F n).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)
    have Gd := ((gnc_actual_radial_word_smoothOn g O o G n).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)
    unfold chartPartial
    change fderiv ℝ (gncActualRealRadialWord n f+gncActualRealRadialWord n g) x (eAxis 1)=_
    rw [(Fd.hasFDerivAt.add Gd.hasFDerivAt).fderiv]
    rfl

theorem gnc_actual_real_radial_word_scale
    (a:ℝ) (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (n:ℕ) :
    EqOn (gncActualRealRadialWord n (fun z=>a*f z))
      (fun z=>a*gncActualRealRadialWord n f z) O := by
  induction n with
  | zero =>
    intro x hx
    rfl
  | succ n ih =>
    intro x hx
    have E : (gncActualRealRadialWord n (fun z=>a*f z))=ᶠ[𝓝 x]
        (fun z=>a*gncActualRealRadialWord n f z) :=
      (show ∀ᶠ z in 𝓝 x,z∈O from o.mem_nhds hx).mono fun z hz=>ih hz
    change chartPartial _ x 1=a*chartPartial _ x 1
    have H : chartPartial (gncActualRealRadialWord n (fun z=>a*f z)) x 1=
      chartPartial (fun z=>a*gncActualRealRadialWord n f z) x 1 := by
      unfold chartPartial
      rw [E.fderiv_eq]
    rw [H]
    exact kn_scaling_actual_chart_partial _ x a 1
      (((gnc_actual_radial_word_smoothOn f O o F n).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))

theorem gnc_actual_real_sheet_add_filtration
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O) (n:ℕ)
    (A:gncRealSheetVanishBelow O f n) (B:gncRealSheetVanishBelow O g n) :
    gncRealSheetVanishBelow O (fun z=>f z+g z) n := by
  intro x hx x0 k hk
  have H := gnc_actual_real_radial_word_add f g O o F G k hx
  change _=gncActualRealRadialWord k f x+gncActualRealRadialWord k g x at H
  rw [H,A x hx x0 k hk,B x hx x0 k hk,add_zero]

theorem gnc_actual_real_sheet_scale_filtration
    (a:ℝ) (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (n:ℕ) (A:gncRealSheetVanishBelow O f n) :
    gncRealSheetVanishBelow O (fun z=>a*f z) n := by
  intro x hx x0 k hk
  have H := gnc_actual_real_radial_word_scale a f O o F k hx
  change _=a*gncActualRealRadialWord k f x at H
  rw [H,A x hx x0 k hk,mul_zero]

theorem gnc_actual_real_sheet_left_smooth_multiplier_filtration
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O) (B:gncRealSheetVanishBelow O g n) :
    gncRealSheetVanishBelow O (f*g) n := by
  have A : gncRealSheetVanishBelow O f 0 :=
    fun _ _ _ k h=>(Nat.not_lt_zero k h).elim
  simpa only [Nat.zero_add] using gnc_actual_real_sheet_taylor_orders_add_under_product f g O o 0 n F G A B

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_real_radial_word_add
#print axioms EMClassification.WedgeEdge.gnc_actual_real_radial_word_scale
#print axioms EMClassification.WedgeEdge.gnc_actual_real_sheet_add_filtration
#print axioms EMClassification.WedgeEdge.gnc_actual_real_sheet_left_smooth_multiplier_filtration
