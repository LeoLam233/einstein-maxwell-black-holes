import integration_tod3.SpinLebesgueCellVariance
import integration_tod3.SpinActualFullCubeMesh
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The true cell normalization: the product of the three means
is precisely Lebesgue measure restricted to the full half-open
cell, divided by h³. There is no extra boundary layer or mesh weight. -/
namespace EMClassification.Tod3.SpinCompactness
open MeasureTheory Set
open scoped ENNReal
noncomputable section

abbrev cubeLebesgue : Measure ((ℝ×ℝ)×ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)

abbrev cubeCell (a c e h : ℝ) : Set ((ℝ×ℝ)×ℝ) :=
  (Ioc a (a+h) ×ˢ Ioc c (c+h)) ×ˢ Ioc e (e+h)

theorem actual_cubeCell_volume (a c e h : ℝ) :
    cubeLebesgue (cubeCell a c e h)=(ENNReal.ofReal h)^3 := by
  simp only [cubeCell,cubeLebesgue,Measure.prod_prod,Real.volume_Ioc,add_sub_cancel_left]
  rw [pow_succ,pow_two]

theorem actual_cube_localProbability_eq_restrict
    (a c e h : ℝ) :
    cubeProbability (intervalCellProb a (a+h)) (intervalCellProb c (c+h))
      (intervalCellProb e (e+h)) =
      ((ENNReal.ofReal h)⁻¹)^3 • cubeLebesgue.restrict (cubeCell a c e h) := by
  let A := (volume : Measure ℝ).restrict (Ioc a (a+h))
  let B := (volume : Measure ℝ).restrict (Ioc c (c+h))
  let C := (volume : Measure ℝ).restrict (Ioc e (e+h))
  let q := (ENNReal.ofReal h)⁻¹
  have gA : intervalCellProb a (a+h)=q • A := by
    unfold intervalCellProb
    rw [add_sub_cancel_left]
  have gB : intervalCellProb c (c+h)=q • B := by
    unfold intervalCellProb
    rw [add_sub_cancel_left]
  have gC : intervalCellProb e (e+h)=q • C := by
    unfold intervalCellProb
    rw [add_sub_cancel_left]
  change ((intervalCellProb a (a+h)).prod (intervalCellProb c (c+h))).prod (intervalCellProb e (e+h))=_
  rw [gA,gB,gC]
  simp only [Measure.prod_smul_left,Measure.prod_smul_right]
  have hR : (A.prod B).prod C=cubeLebesgue.restrict (cubeCell a c e h) := by
    unfold A B C cubeCell cubeLebesgue
    rw [Measure.prod_restrict,Measure.prod_restrict]
  rw [hR]
  change q • q • q • _ = q^3 • _
  simp only [smul_smul,pow_succ,pow_zero,one_mul,mul_assoc]

theorem actual_cubeCell_integral_probability
    (a c e h : ℝ) (h0 : 0<h) (u : ((ℝ×ℝ)×ℝ)→ℝ) :
    (∫ x,u x ∂cubeProbability (intervalCellProb a (a+h)) (intervalCellProb c (c+h))
      (intervalCellProb e (e+h)))=
      (h⁻¹)^3*(∫ x in cubeCell a c e h,u x ∂cubeLebesgue) := by
  rw [actual_cube_localProbability_eq_restrict a c e h,integral_smul_measure,
    ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofReal h0.le,smul_eq_mul]

theorem actual_cubeCell_measure_in_mesh (a c e h : ℝ) (n : ℕ) (k : CubeIndex n) :
    trueMeshCell a c e h k=
      cubeCell (a+(k.1.1 : ℕ)*h) (c+(k.1.2 : ℕ)*h) (e+(k.2 : ℕ)*h) h := by
  unfold trueMeshCell cubeCell meshCell meshPoint
  congr 1
  · congr 1 <;> congr 1 <;> push_cast <;> ring
  · congr 1; push_cast; ring

#print axioms actual_cubeCell_volume
#print axioms actual_cubeCell_integral_probability
#print axioms actual_cubeCell_measure_in_mesh
end
end EMClassification.Tod3.SpinCompactness

