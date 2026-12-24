import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two independent actual radial integrals of the C30R
Newton Hessian Hölder estimate. They are finite on the full
near and infinite far ranges with the correct α and 1−α costs. -/
namespace EMClassification.Tod4
open Set MeasureTheory
open scoped BigOperators
noncomputable section

theorem graphSchauder_near_radial_exact (α R : ℝ) (hα : 0<α) (_hR : 0<R) :
    (∫ r : ℝ in (0:ℝ)..R, r^(α-1))=R^α/α := by
  rw [integral_rpow (Or.inl (by linarith) : -1<α-1 ∨ _),show α-1+1=α by ring,
    Real.zero_rpow hα.ne',sub_zero]

theorem graphSchauder_far_radial_exact (α s : ℝ) (hα : α<1) (hs : 0<s) :
    s*(∫ r : ℝ in Ioi (2*s), r^(α-2))=(2:ℝ)^(α-1)*s^α/(1-α) := by
  rw [integral_Ioi_rpow_of_lt (a:=α-2) (by linarith) (by positivity),
    show α-2+1=α-1 by ring, Real.mul_rpow (by norm_num) hs.le]
  have hh : s*s^(α-1)=s^α := by
    calc
      _ = s^(1:ℝ)*s^(α-1) := by rw [Real.rpow_one]
      _ = s^((1:ℝ)+(α-1)) := (Real.rpow_add hs _ _).symm
      _ = _ := by congr 1; ring
  have hD : 1-α≠0 := sub_ne_zero.mpr (Ne.symm hα.ne)
  have hD' : α-1≠0 := sub_ne_zero.mpr hα.ne
  field_simp [hD,hD']
  rw [←hh]
  ring

theorem graphSchauder_radial_both_prices (α s : ℝ) (hα : 0<α) (hα₁ : α<1) (hs : 0<s) :
    (∫ r : ℝ in (0:ℝ)..(3*s), r^(α-1)) +
      s*(∫ r : ℝ in Ioi (2*s), r^(α-2)) =
      ((3:ℝ)^α/α+(2:ℝ)^(α-1)/(1-α))*s^α := by
  rw [graphSchauder_near_radial_exact α (3*s) hα (by positivity),
    graphSchauder_far_radial_exact α s hα₁ hs,
    Real.mul_rpow (by norm_num) hs.le]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphSchauder_near_radial_exact
#print axioms EMClassification.Tod4.graphSchauder_far_radial_exact
#print axioms EMClassification.Tod4.graphSchauder_radial_both_prices