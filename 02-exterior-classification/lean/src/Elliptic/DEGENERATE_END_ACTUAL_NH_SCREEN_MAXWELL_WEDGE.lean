import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact two-dimensional Maxwell shear cancellation in
C30R §5. Keep the same oriented volume and the same W one-form;
all signs are computed in a genuine positive screen frame. -/
namespace EMClassification.Tod4
open Matrix
open scoped BigOperators
noncomputable section

abbrev ActualNHScreenOne := Fin 2→ℝ

def actualNHScreenWedge (v w : ActualNHScreenOne) : ℝ := v 0*w 1-v 1*w 0

def actualNHScreenStar (v : ActualNHScreenOne) : ActualNHScreenOne :=
  ![-v 1,v 0]

def actualNHScreenNormSq (v : ActualNHScreenOne) : ℝ := v 0^2+v 1^2

theorem actualNH_screen_star_wedge_is_negative_energy (v : ActualNHScreenOne) :
    actualNHScreenWedge (actualNHScreenStar v) v= -actualNHScreenNormSq v := by
  simp [actualNHScreenWedge,actualNHScreenStar,actualNHScreenNormSq]
  ring

theorem actualNH_original_density_Maxwell_signed_wedge
    (U V : ℝ) (dU dV A B : ActualNHScreenOne)
    (hB : B=dV-U • actualNHScreenStar A)
    (Maxwell : dU+V • actualNHScreenStar A=actualNHScreenStar B) :
    -(2*actualNHScreenNormSq B)=
      2*actualNHScreenWedge dU dV-
        actualNHScreenWedge ((2*U) • dU+(2*V) • dV) (actualNHScreenStar A) := by
  have X : -(2*actualNHScreenNormSq B)=2*actualNHScreenWedge (actualNHScreenStar B) B := by
    rw [actualNH_screen_star_wedge_is_negative_energy]
    ring
  rw [X,←Maxwell]
  nth_rw 1 [hB]
  unfold actualNHScreenWedge
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem actualNH_density_Maxwell_screen_vanishes_under_same_Stokes
    (I J : ℝ) (I₀ : 0≤I) (J₀ : 0≤J) (S : -(2*J)=I) :
    I=0∧J=0 := by
  constructor <;> linarith only [I₀,J₀,S]

theorem actualNH_density_fields_directional_derivatives_after_shear_vanishes
    (U V : ℝ) (dU dV W : ActualNHScreenOne)
    (g₁ : dU= -V • actualNHScreenStar W)
    (g₂ : dV=U • actualNHScreenStar W) :
    (∑ i : Fin 2,dU i*W i)=0 ∧
      (∑ i : Fin 2,dV i*W i)=0 ∧
      (2*U) • dU+(2*V) • dV=0 := by
  constructor
  · rw [g₁,Fin.sum_univ_two]
    simp only [Pi.smul_apply,smul_eq_mul,actualNHScreenStar,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  constructor
  · rw [g₂,Fin.sum_univ_two]
    simp only [Pi.smul_apply,smul_eq_mul,actualNHScreenStar,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  · funext i
    rw [g₁,g₂]
    simp only [Pi.smul_apply,Pi.add_apply,Pi.zero_apply,smul_eq_mul]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_original_density_Maxwell_signed_wedge
#print axioms EMClassification.Tod4.actualNH_density_Maxwell_screen_vanishes_under_same_Stokes
#print axioms EMClassification.Tod4.actualNH_density_fields_directional_derivatives_after_shear_vanishes
