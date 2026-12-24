import TOD2_CORNER_GNC_ACTUAL_RADIAL_DILATION_WORD_R3

/-! The exact top-order angular Ricci transport from its true
principal two derivative rows. Curvature equations and periodic
vanishing are downstream, not invoked by this identity. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_radial_words_congr_on_open
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (E:EqOn f g O) (n:ℕ) :
    EqOn (gncActualRealRadialWord n f) (gncActualRealRadialWord n g) O := by
  induction n with
  | zero => exact E
  | succ n IH =>
    intro x hx
    have A : gncActualRealRadialWord n f=ᶠ[𝓝 x] gncActualRealRadialWord n g :=
      Filter.Eventually.mono (o.mem_nhds hx) (fun _ hz=>IH hz)
    exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis 1)) A.fderiv_eq

theorem gnc_actual_angular_Ricci_top_word_transport_from_true_rows
    (p ricciDot R linear products:SpaceTimeModel→ℝ) (κ:ℝ)
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (x:SpaceTimeModel)
    (hx:x∈O) (xr:axisRead 1 x=0)
    (P:ContDiffOn ℝ ∞ p O) (RF:ContDiffOn ℝ ∞ R O)
    (LF:ContDiffOn ℝ ∞ linear O) (TF:ContDiffOn ℝ ∞ products O)
    (RV:gncRealSheetVanishBelow O R (n+2))
    (LV:gncRealSheetVanishBelow O linear (n+1))
    (TV:gncActualRealRadialWord n products x=0)
    (E:EqOn ricciDot
      (fun z=> -(chartPartial (fun y=>chartPartial p y 0) z 1)-
        κ*chartPartial (fun y=>axisRead 1 y*chartPartial p y 1) z 1+
        chartPartial R z 1/2+linear z+products z) O) :
    gncActualRealRadialWord n ricciDot x=
      -(chartPartial (gncActualRealRadialWord (n+1) p) x 0+
        κ*(n+1:ℕ)*gncActualRealRadialWord (n+1) p x) := by
  let d := fun z=>chartPartial p z 0
  let s := fun z=>axisRead 1 z*chartPartial p z 1
  let A := fun z=> (-1:ℝ)*chartPartial d z 1
  let B := fun z=> (-κ)*chartPartial s z 1
  let C := fun z=>(1/2:ℝ)*chartPartial R z 1
  have df : ContDiffOn ℝ ∞ d O := gnc_actual_smooth_partial_on_open _ O o P 0
  have sf : ContDiffOn ℝ ∞ s O :=
    ((axisRead 1).contDiff.contDiffOn).mul (gnc_actual_smooth_partial_on_open _ O o P 1)
  have af := gnc_actual_smooth_partial_on_open _ O o df 1
  have bf := gnc_actual_smooth_partial_on_open _ O o sf 1
  have cf := gnc_actual_smooth_partial_on_open _ O o RF 1
  have Af : ContDiffOn ℝ ∞ A O := contDiffOn_const.mul af
  have Bf : ContDiffOn ℝ ∞ B O := contDiffOn_const.mul bf
  have Cf : ContDiffOn ℝ ∞ C O := contDiffOn_const.mul cf
  have CV : gncActualRealRadialWord n C x=0 := by
    have U := gnc_actual_real_radial_word_scale (1/2) _ O o cf n hx
    change _=(1/2)*gncActualRealRadialWord n (fun z=>chartPartial R z 1) x at U
    rw [U,gnc_actual_radial_word_succ_eq_commuted_derivative,
      RV x hx xr (n+1) (Nat.lt_succ_self _),mul_zero]
  have AV : gncActualRealRadialWord n A x= -chartPartial (gncActualRealRadialWord (n+1) p) x 0 := by
    have U := gnc_actual_real_radial_word_scale (-1) _ O o af n hx
    change _=(-1)*gncActualRealRadialWord n (fun z=>chartPartial d z 1) x at U
    rw [U,gnc_actual_radial_word_succ_eq_commuted_derivative]
    unfold d
    rw [←gnc_actual_radial_word_commutes_with_coordinate_derivative p O o P (n+1) 0 hx]
    ring
  have BV : gncActualRealRadialWord n B x=
      -κ*((n+1:ℕ)*gncActualRealRadialWord (n+1) p x) := by
    have U := gnc_actual_real_radial_word_scale (-κ) _ O o bf n hx
    change _=(-κ)*gncActualRealRadialWord n (fun z=>chartPartial s z 1) x at U
    rw [U,gnc_actual_radial_word_succ_eq_commuted_derivative]
    unfold s
    rw [gnc_actual_sheet_radial_dilation_first_coefficient p O o P n x hx xr]
  have Q : EqOn ricciDot (fun z=>A z+B z+C z+linear z+products z) O := by
    intro z hz
    rw [E hz]
    unfold A B C d s
    ring
  have Q0 := gnc_actual_radial_words_congr_on_open _ _ O o Q n hx
  change gncActualRealRadialWord n ricciDot x=
    gncActualRealRadialWord n (fun z=>A z+B z+C z+linear z+products z) x at Q0
  have add (f g:SpaceTimeModel→ℝ) (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O) :
      gncActualRealRadialWord n (fun z=>f z+g z) x=
      gncActualRealRadialWord n f x+gncActualRealRadialWord n g x :=
    gnc_actual_real_radial_word_add f g O o F G n hx
  rw [Q0,add _ _ (((Af.add Bf).add Cf).add LF) TF,
    add _ _ ((Af.add Bf).add Cf) LF,add _ _ (Af.add Bf) Cf,add A B Af Bf,AV,BV,CV,LV x hx xr n
      (Nat.lt_succ_self _),TV]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_angular_Ricci_top_word_transport_from_true_rows