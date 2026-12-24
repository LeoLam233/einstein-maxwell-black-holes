import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RADIAL_REMAINDER_TIME_ORDER_R3
import TOD2_CORNER_GNC_ACTUAL_AMBIENT_COMPLEX_HELICITY_R3

/-! The actual GNC Maxwell Y uses the same shifted ambient
null pair and no altered field. In each real slot its leading term
is X+κ r J. Both remainder blocks have their actual different
time orders: r·(shift·B) uses m, r²·(quadratic·J) uses m−1. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualYTimeRemainderValue (r f1 h2 h3 p q s J B2 B3:ℝ) : ℝ :=
  r*(gncActualShift2 h2 h3 p q s*B2+gncActualShift3 h2 h3 p q s*B3)+
    r*(r*((1/2:ℝ)*gncActualRadialQuadratic f1 h2 h3 p q s*J))

set_option maxHeartbeats 900000 in
theorem gnc_actual_same_Y_native_decomposition
    (κ r f1 h2 h3 p q s X J B2 B3:ℝ) :
    let a := r*(-2*κ+r*f1)
    let b := r*h2
    let c := r*h3
    let d := gncScreenDet p q s
    let b2 := (q*c-s*b)/d
    let b3 := (q*b-p*c)/d
    let G := -a-b*b2-c*b3
    X+(G/2)*J+b2*B2+b3*B3=X+(r*(κ*J)+gncActualYTimeRemainderValue r f1 h2 h3 p q s J B2 B3) := by
  change X+((-(r*(-2*κ+r*f1))-(r*h2)*((q*(r*h3)-s*(r*h2))/gncScreenDet p q s)-
      (r*h3)*((q*(r*h2)-p*(r*h3))/gncScreenDet p q s))/2)*J+
      ((q*(r*h3)-s*(r*h2))/gncScreenDet p q s)*B2+
      ((q*(r*h2)-p*(r*h3))/gncScreenDet p q s)*B3=_
  unfold gncActualYTimeRemainderValue gncActualRadialQuadratic gncActualShift2 gncActualShift3
  simp only [div_eq_mul_inv]
  ring

theorem gnc_actual_same_Y_remainder_time_order
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (f1 h2 h3 p q s J B2 B3:SpaceTimeModel→ℝ)
    (D:∀x∈O,gncScreenDet (p x) (q x) (s x)≠0)
    (F1:gncActualTimeFlatOrder O n f1)
    (H2:gncActualTimeFlatOrder O (n+1) h2) (H3:gncActualTimeFlatOrder O (n+1) h3)
    (P:gncActualTimeFlatOrder O (n+1) p) (Q:gncActualTimeFlatOrder O (n+1) q)
    (S:gncActualTimeFlatOrder O (n+1) s)
    (Jt:gncActualTimeFlatOrder O n J)
    (B2t:gncActualTimeFlatOrder O (n+1) B2) (B3t:gncActualTimeFlatOrder O (n+1) B3) :
    gncActualTimeFlatOrder O (n+2)
      (fun z=>gncActualYTimeRemainderValue (axisRead 1 z) (f1 z) (h2 z) (h3 z) (p z) (q z) (s z)
        (J z) (B2 z) (B3 z)) := by
  let a := fun z=>gncActualShift2 (h2 z) (h3 z) (p z) (q z) (s z)
  let b := fun z=>gncActualShift3 (h2 z) (h3 z) (p z) (q z) (s z)
  have ab := gnc_actual_time_flat_inverse_shift_coefficients O o (n+1) h2 h3 p q s D H2 H3 P Q S
  have aH : gncActualTimeFlatOrder O (n+1) a := ab.1
  have bH : gncActualTimeFlatOrder O (n+1) b := ab.2
  have nr (v:SpaceTimeModel→ℝ) (V:gncActualTimeFlatOrder O (n+1) v) :
      gncActualTimeFlatOrder O n v := gnc_actual_time_flat_weakens v O n (n+1) (by omega) V
  have T : gncActualTimeFlatOrder O (n+1) (fun z=>a z*B2 z+b z*B3 z) :=
    gnc_actual_time_flat_add _ _ O o (n+1) (gnc_actual_time_flat_mul _ _ O o (n+1) aH B2t)
      (gnc_actual_time_flat_mul _ _ O o (n+1) bH B3t)
  let U := fun z=>gncActualRadialQuadratic (f1 z) (h2 z) (h3 z) (p z) (q z) (s z)
  have MN := gnc_actual_time_flat_sub (fun _=>0) f1 O o n (gnc_actual_time_flat_const O n 0) F1
  have neg : gncActualTimeFlatOrder O n (fun z=> -f1 z) := by simpa only [zero_sub] using MN
  have D2 := gnc_actual_time_flat_mul h2 a O o n (nr h2 H2) (nr a aH)
  have D3 := gnc_actual_time_flat_mul h3 b O o n (nr h3 H3) (nr b bH)
  have Uc : gncActualTimeFlatOrder O n U :=
    gnc_actual_time_flat_sub _ _ O o n (gnc_actual_time_flat_sub _ _ O o n neg D2) D3
  have QJ : gncActualTimeFlatOrder O n (fun z=>(1/2:ℝ)*U z*J z) :=
    gnc_actual_time_flat_mul _ _ O o n
      (gnc_actual_time_flat_mul _ _ O o n (gnc_actual_time_flat_const O n (1/2)) Uc) Jt
  exact gnc_actual_time_flat_add _ _ O o (n+2)
    (gnc_actual_time_flat_radial_factor O o (n+1) _ T)
    (gnc_actual_time_flat_radial_factor O o (n+1) _
      (gnc_actual_time_flat_radial_factor O o n _ QJ))

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_same_Y_native_decomposition
#print axioms EMClassification.WedgeEdge.gnc_actual_same_Y_remainder_time_order
