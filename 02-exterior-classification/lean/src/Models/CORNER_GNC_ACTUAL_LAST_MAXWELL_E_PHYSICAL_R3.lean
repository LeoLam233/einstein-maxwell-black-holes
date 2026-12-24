import TOD2_CORNER_GNC_ACTUAL_LAST_MAXWELL_E_ADVANCE_R3
import TOD2_CORNER_GNC_ACTUAL_SAME_COMPLEX_NATIVE_Y_R3
import TOD2_CORNER_GNC_ACTUAL_CUT_STAR_TIME_ORDER_R3

/-! The last literal electric slot is recovered from the actual
nonorthogonal-screen Hodge identity. Neither the square-root
coefficient nor the two shifts are independent data. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1250000 in
theorem gnc_actual_last_Maxwell_E_recovers_full_order_from_same_physical_screen
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (Z:SpaceTimeModel→Two)
    (sameZ:Z=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F)
    (FP:∀z∈O,∀i j:Ix4,F z j i= -F z i j)
    (Zsk:∀z∈O,skew (Z z)) (Pp:∀z∈O,0<p z)
    (Dp:∀z∈O,0<gncScreenDet (p z) (q z) (s z))
    (H₂:gncActualTimeFlatOrder O (n+1) h₂) (H₃:gncActualTimeFlatOrder O (n+1) h₃)
    (Tp:gncActualTimeFlatOrder O (n+2) p) (Tq:gncActualTimeFlatOrder O (n+2) q)
    (Ts:gncActualTimeFlatOrder O (n+2) s)
    (JT₂:gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z 1 2))
    (JT₃:gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z 1 3))
    (BT:gncActualComplexTimeFlatOrder O (n+2) (fun z=>Z z 2 3)) :
    gncActualComplexTimeFlatOrder O (n+2) (fun z=>Z z 0 1) := by
  let D:=fun z=>gncScreenDet (p z) (q z) (s z)
  let c:=fun z=>Real.sqrt (D z)/D z
  let A₂:=fun z=>gncActualShift2 (h₂ z) (h₃ z) (p z) (q z) (s z)
  let A₃:=fun z=>gncActualShift3 (h₂ z) (h₃ z) (p z) (q z) (s z)
  have DS : gncActualTimeFlatOrder O (n+2) D := by
    unfold D gncScreenDet
    rw [show (fun z=>p z*s z-q z^2)=(fun z=>p z*s z-q z*q z) by funext z;ring]
    exact gnc_actual_time_flat_sub _ _ O o (n+2) (gnc_actual_time_flat_mul _ _ O o (n+2) Tp Ts)
      (gnc_actual_time_flat_mul _ _ O o (n+2) Tq Tq)
  have DI := gnc_actual_time_flat_inv D O o (n+2) DS (fun z Zr=>(Dp z Zr).ne')
  have Dr := gnc_actual_time_flat_sqrt D O o (n+2) DS Dp
  have CS : gncActualTimeFlatOrder O (n+2) c := by
    unfold c
    simp only [div_eq_mul_inv]
    exact gnc_actual_time_flat_mul _ _ O o (n+2) Dr DI
  have short (u:SpaceTimeModel→ℝ) (T:gncActualTimeFlatOrder O (n+2) u) :
      gncActualTimeFlatOrder O (n+1) u :=
    gnc_actual_time_flat_weakens _ O (n+1) (n+2) (Nat.le_succ _) T
  have ⟨S₂,S₃⟩ := gnc_actual_time_flat_inverse_shift_coefficients O o (n+1)
    h₂ h₃ p q s (fun z Zr=>(Dp z Zr).ne') H₂ H₃ (short p Tp) (short q Tq) (short s Ts)
  refine gnc_actual_last_Maxwell_literal_E_word O o n (fun z=>Z z 0 1) (fun z=>Z z 2 3)
    (fun z=>Z z 1 2) (fun z=>Z z 1 3) c A₂ A₃ CS S₂ S₃ BT JT₂ JT₃ ?_
  intro z Zr
  let r:=axisRead 1 z
  let a:=r*(-2*κ+r*f₁ z)
  let b:=r*h₂ z
  let b':=r*h₃ z
  have H := (gnc_actual_ambient_same_Maxwell_cut_helicities a b b' (p z) (q z) (s z)
    (Pp z Zr) (Dp z Zr) (F z) (FP z Zr)).2.2
  have Zsame : Z z=complexPhysicalPair (F z) (physicalPointDual (gncMetricMat a b b' (p z) (q z) (s z)) (F z) 1) := by
    rw [sameZ]
    rfl
  change gncAmbientComplexE ((q z*b'-s z*b)/D z) ((q z*b-p z*b')/D z)
    (complexPhysicalPair (F z) (physicalPointDual (gncMetricMat a b b' (p z) (q z) (s z)) (F z) 1))=_
    at H
  rw [←Zsame] at H
  have W₂ : (q z*b'-s z*b)/D z=r*A₂ z := by unfold b b' A₂ gncActualShift2 D; simp only [div_eq_mul_inv]; ring
  have W₃ : (q z*b-p z*b')/D z=r*A₃ z := by unfold b b' A₃ gncActualShift3 D; simp only [div_eq_mul_inv]; ring
  rw [W₂,W₃] at H
  unfold gncAmbientComplexE at H
  rw [show Z z 2 1= -Z z 1 2 from Zsk z Zr 2 1,
      show Z z 3 1= -Z z 1 3 from Zsk z Zr 3 1] at H
  change Z z 0 1+((r*A₂ z:ℝ):ℂ)*(-Z z 1 2)+((r*A₃ z:ℝ):ℂ)*(-Z z 1 3)=
    Complex.I*(c z:ℂ)*Z z 2 3 at H
  linear_combination H

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_last_Maxwell_E_recovers_full_order_from_same_physical_screen
