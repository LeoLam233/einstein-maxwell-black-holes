import TOD2_CORNER_GNC_ACTUAL_COMPLEX_NULL_SCREEN_HELICITY_R5
import TOD2_CORNER_GNC_PERIODIC_TRANSPORT_AND_STAR_SPLIT_R3

/-! Since the leading actual cut metric is stationary, the
actual fixed screen star preserves the helicity of the time
derivative too. This supplies the missing second derivative
eigenspace input to the periodic transport, rather than postulating it. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem gnc_actual_fixed_screen_star_has_real_derivative
    (p q s:ℝ) (j dj:ℝ→Fin 2→ℂ)
    (D:∀t i,HasDerivAt (fun z=>j z i) (dj t i) t) (t:ℝ) (i:Fin 2) :
    HasDerivAt (fun z=>gncNullCutComplexStar p q s (j z) i)
      (gncNullCutComplexStar p q s (dj t) i) t := by
  let c : ℂ := (Real.sqrt (gncScreenDet p q s)/gncScreenDet p q s:ℝ)
  fin_cases i
  · simpa [gncNullCutComplexStar,c] using
      ((((D t 0).const_mul (q:ℂ)).sub ((D t 1).const_mul (p:ℂ))).const_mul c)
  · simpa [gncNullCutComplexStar,c] using
      ((((D t 0).const_mul (s:ℂ)).sub ((D t 1).const_mul (q:ℂ))).const_mul c)

theorem gnc_actual_fixed_screen_derivative_remains_in_helicity
    (p q s:ℝ) (j dj:ℝ→Fin 2→ℂ)
    (D:∀t i,HasDerivAt (fun z=>j z i) (dj t i) t)
    (E:∀t,gncNullCutComplexStar p q s (j t)=Complex.I • j t) (t:ℝ) :
    gncNullCutComplexStar p q s (dj t)=Complex.I • dj t := by
  funext i
  have A := gnc_actual_fixed_screen_star_has_real_derivative p q s j dj D t i
  have B : HasDerivAt (fun z=>Complex.I*j z i) (Complex.I*dj t i) t := (D t i).const_mul _
  have Q : (fun z=>gncNullCutComplexStar p q s (j z) i)=fun z=>Complex.I*j z i := by
    funext z
    exact congr_fun (E z) i
  rw [Q] at A
  exact A.deriv.symm.trans B.deriv

theorem gnc_actual_periodic_raw_Y_and_J_dot_zero
    (P κ p q s:ℝ) (P0:0<P) (n:ℕ)
    (J j dj y:ℝ→Fin 2→ℂ)
    (Period:J 0=J P)
    (D:∀t i,HasDerivAt (fun z=>J z i) (j t i) t)
    (DD:∀t i,HasDerivAt (fun z=>j z i) (dj t i) t)
    (E:∀t,gncNullCutComplexStar p q s (j t)=Complex.I • j t)
    (Y:∀t,gncNullCutComplexStar p q s (y t)=(-Complex.I) • y t)
    (C:∀t,dj t+((((n+1:ℕ):ℝ)*κ:ℝ):ℂ) • j t=y t) :
    (∀t,j t=0) ∧ ∀t,y t=0 := by
  exact gnc_Maxwell_leading_opposite_helicity_transport P (((n+1:ℕ):ℝ)*κ) 1
    P0 one_ne_zero (gncNullCutComplexStar p q s) J j dj y Period D DD E
    (gnc_actual_fixed_screen_derivative_remains_in_helicity p q s j dj DD E) Y (by simpa using C)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_fixed_screen_derivative_remains_in_helicity
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_raw_Y_and_J_dot_zero
