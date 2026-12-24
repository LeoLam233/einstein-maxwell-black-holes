import TOD2_CORNER_GNC_ACTUAL_CUT_STAR_TIME_ORDER_R3

/-! The two screen Hodge eigenspaces survive the first
possibly nonstationary time-radial jet. This is a same-field
statement: either the screen is flat one order further, or
the actual argument vanishes on the null sheet. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_dot_jet_congr_on_open
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (E:EqOn f g O)
    (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) : gncActualDotJet n f x=gncActualDotJet n g x := by
  apply gnc_actual_radial_words_congr_on_open _ _ O o _ n hx
  intro y hy
  have H : f=ᶠ[𝓝 y] g := (show ∀ᶠz in 𝓝 y,z∈O from o.mem_nhds hy).mono (fun z hz=>E hz)
  unfold gncActualTimePartial chartPartial
  rw [H.fderiv_eq]

theorem gnc_actual_cut_star_dot_rows
    (O:Set SpaceTimeModel) (o:IsOpen O) (n k l:ℕ) (L:n<k+l)
    (p q s:SpaceTimeModel→ℝ) (P:gncActualTimeFlatOrder O k p)
    (Q:gncActualTimeFlatOrder O k q) (S:gncActualTimeFlatOrder O k s)
    (D:∀x∈O,0<gncScreenDet (p x) (q x) (s x))
    (u:Fin 2→SpaceTimeModel→ℝ)
    (U:∀j,gncActualTimeFlatOrder O n (u j)) (A:∀j,gncRealSheetVanishBelow O (u j) l)
    (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0) (i:Fin 2) :
    gncActualDotJet n (fun z=>gncNullCutStar (p z) (q z) (s z) (fun j=>u j z) i) x=
      gncNullCutStar (p x) (q x) (s x) (fun j=>gncActualDotJet n (u j) x) i := by
  let a := fun j z=>gncActualCutStarCoeff (p z) (q z) (s z) i j
  have H (j:Fin 2) : gncActualTimeFlatOrder O k (a j) :=
    gnc_actual_cut_star_coeff_time_order O o k p q s P Q S D i j
  rw [gnc_actual_cut_star_reads_two_coefficients]
  calc
    _=gncActualDotJet n (fun z=>a 0 z*u 0 z+a 1 z*u 1 z) x :=
      gnc_actual_dot_jet_congr_on_open _ _ O o
        (fun z _=>gnc_actual_cut_star_reads_two_coefficients (p z) (q z) (s z) _ i) n x hx
    _=gncActualDotJet n (fun z=>a 0 z*u 0 z) x+gncActualDotJet n (fun z=>a 1 z*u 1 z) x :=
      gnc_actual_dot_jet_add _ _ O o ((H 0).1.mul (U 0).1) ((H 1).1.mul (U 1).1) n x hx
    _=_ := congrArg₂ (·+·)
      (gnc_actual_dot_jet_mul_first_varying _ _ O o n k l L (H 0) (U 0) (A 0) x hx x0)
      (gnc_actual_dot_jet_mul_first_varying _ _ O o n k l L (H 1) (U 1) (A 1) x hx x0)

def gncActualComplexDotJet (n:ℕ) (Z:SpaceTimeModel→Fin 2→ℂ) (x:SpaceTimeModel) (i:Fin 2) : ℂ :=
  ⟨gncActualDotJet n (fun z=>(Z z i).re) x,gncActualDotJet n (fun z=>(Z z i).im) x⟩

set_option maxHeartbeats 950000 in
theorem gnc_actual_cut_star_dot_retains_same_helicity
    (O:Set SpaceTimeModel) (o:IsOpen O) (n k l:ℕ) (L:n<k+l)
    (p q s:SpaceTimeModel→ℝ) (P:gncActualTimeFlatOrder O k p)
    (Q:gncActualTimeFlatOrder O k q) (S:gncActualTimeFlatOrder O k s)
    (D:∀x∈O,0<gncScreenDet (p x) (q x) (s x))
    (Z:SpaceTimeModel→Fin 2→ℂ) (c:ℝ)
    (U:∀j,gncActualTimeFlatOrder O n (fun z=>(Z z j).re) ∧
          gncActualTimeFlatOrder O n (fun z=>(Z z j).im))
    (A:∀j,gncRealSheetVanishBelow O (fun z=>(Z z j).re) l ∧
          gncRealSheetVanishBelow O (fun z=>(Z z j).im) l)
    (E:∀z∈O,gncNullCutComplexStar (p z) (q z) (s z) (Z z)=((c:ℂ)*Complex.I) • Z z)
    (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0) :
    gncNullCutComplexStar (p x) (q x) (s x) (gncActualComplexDotJet n Z x)=
      ((c:ℂ)*Complex.I) • gncActualComplexDotJet n Z x := by
  funext i
  let Vr := fun j z=>(Z z j).re
  let Vi := fun j z=>(Z z j).im
  have Er : EqOn (fun z=>gncNullCutStar (p z) (q z) (s z) (fun j=>Vr j z) i)
      (fun z=> -c*Vi i z) O := by
    intro z hz
    change gncNullCutStar (p z) (q z) (s z) (fun j=>(Z z j).re) i= -c*(Z z i).im
    rw [←(gnc_actual_complex_cut_star_re_im (p z) (q z) (s z) (Z z) i).1]
    have H := congrArg Complex.re (congrFun (E z hz) i)
    change (gncNullCutComplexStar (p z) (q z) (s z) (Z z) i).re=(((c:ℂ)*Complex.I)*Z z i).re at H
    simpa [Complex.mul_re,Complex.mul_im] using H
  have Ei : EqOn (fun z=>gncNullCutStar (p z) (q z) (s z) (fun j=>Vi j z) i)
      (fun z=>c*Vr i z) O := by
    intro z hz
    change gncNullCutStar (p z) (q z) (s z) (fun j=>(Z z j).im) i=c*(Z z i).re
    rw [←(gnc_actual_complex_cut_star_re_im (p z) (q z) (s z) (Z z) i).2]
    have H := congrArg Complex.im (congrFun (E z hz) i)
    change (gncNullCutComplexStar (p z) (q z) (s z) (Z z) i).im=(((c:ℂ)*Complex.I)*Z z i).im at H
    simpa [Complex.mul_re,Complex.mul_im] using H
  apply Complex.ext
  · rw [(gnc_actual_complex_cut_star_re_im (p x) (q x) (s x) (gncActualComplexDotJet n Z x) i).1]
    change gncNullCutStar (p x) (q x) (s x) (fun j=>gncActualDotJet n (Vr j) x) i=
      (((c:ℂ)*Complex.I)*gncActualComplexDotJet n Z x i).re
    rw [←gnc_actual_cut_star_dot_rows O o n k l L p q s P Q S D Vr
      (fun j=>(U j).1) (fun j=>(A j).1) x hx x0 i]
    rw [gnc_actual_dot_jet_congr_on_open _ _ O o Er n x hx,
      gnc_actual_dot_jet_mul_stationary_screen _ _ O o n
        (gnc_actual_time_flat_const O (n+1) (-c)) (U i).2 x hx x0]
    simp [Complex.mul_re,Complex.mul_im,gncActualComplexDotJet]
  · rw [(gnc_actual_complex_cut_star_re_im (p x) (q x) (s x) (gncActualComplexDotJet n Z x) i).2]
    change gncNullCutStar (p x) (q x) (s x) (fun j=>gncActualDotJet n (Vi j) x) i=
      (((c:ℂ)*Complex.I)*gncActualComplexDotJet n Z x i).im
    rw [←gnc_actual_cut_star_dot_rows O o n k l L p q s P Q S D Vi
      (fun j=>(U j).2) (fun j=>(A j).2) x hx x0 i]
    rw [gnc_actual_dot_jet_congr_on_open _ _ O o Ei n x hx,
      gnc_actual_dot_jet_mul_stationary_screen _ _ O o n
        (gnc_actual_time_flat_const O (n+1) c) (U i).1 x hx x0]
    simp [Complex.mul_re,Complex.mul_im,gncActualComplexDotJet]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_cut_star_dot_rows
#print axioms EMClassification.WedgeEdge.gnc_actual_cut_star_dot_retains_same_helicity
