import integration_tod3.SpinActualConnectedFinitePhysicalCubes
import integration_tod3.SpinActualSameSubsequenceFullCubes
import integration_tod3.SpinActualWeakSmooth
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! The chart balls used to obtain a connected physical core in
C30R are the open Cartesian cubes. Their exact Lebesgue restrictions
equal the full half-open-cell restriction used by Rellich. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter Function MeasureTheory SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

def actualOpenCube (a c e L : ℝ) : Set CubePoint :=
  (Ioo a (a+L) ×ˢ Ioo c (c+L)) ×ˢ Ioo e (e+L)

def actualClosedCube (a c e L : ℝ) : Set CubePoint :=
  (Icc a (a+L) ×ˢ Icc c (c+L)) ×ˢ Icc e (e+L)

theorem actual_open_chart_ball_is_cartesian_cube (c : CubePoint) (r : ℝ) :
    Metric.ball c r=actualOpenCube (c.1.1-r) (c.1.2-r) (c.2-r) (2*r) := by
  ext x
  change dist x c<r↔
    ((c.1.1-r<x.1.1 ∧ x.1.1<c.1.1-r+2*r) ∧
      (c.1.2-r<x.1.2 ∧ x.1.2<c.1.2-r+2*r)) ∧
    (c.2-r<x.2 ∧ x.2<c.2-r+2*r)
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨d,e⟩⟩,⟨f,g⟩⟩
    exact ⟨⟨⟨by linarith only [a],by linarith only [b]⟩,
      ⟨by linarith only [d],by linarith only [e]⟩⟩,
      ⟨by linarith only [f],by linarith only [g]⟩⟩
  · rintro ⟨⟨⟨a,b⟩,⟨d,e⟩⟩,⟨f,g⟩⟩
    exact ⟨⟨⟨by linarith only [a],by linarith only [b]⟩,
      ⟨by linarith only [d],by linarith only [e]⟩⟩,
      ⟨by linarith only [f],by linarith only [g]⟩⟩

theorem actual_closed_chart_ball_is_cartesian_cube (c : CubePoint) (r : ℝ) :
    Metric.closedBall c r=actualClosedCube (c.1.1-r) (c.1.2-r) (c.2-r) (2*r) := by
  ext x
  change dist x c≤r↔
    ((c.1.1-r≤x.1.1 ∧ x.1.1≤c.1.1-r+2*r) ∧
      (c.1.2-r≤x.1.2 ∧ x.1.2≤c.1.2-r+2*r)) ∧
    (c.2-r≤x.2 ∧ x.2≤c.2-r+2*r)
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨d,e⟩⟩,⟨f,g⟩⟩
    exact ⟨⟨⟨by linarith only [a],by linarith only [b]⟩,
      ⟨by linarith only [d],by linarith only [e]⟩⟩,
      ⟨by linarith only [f],by linarith only [g]⟩⟩
  · rintro ⟨⟨⟨a,b⟩,⟨d,e⟩⟩,⟨f,g⟩⟩
    exact ⟨⟨⟨by linarith only [a],by linarith only [b]⟩,
      ⟨by linarith only [d],by linarith only [e]⟩⟩,
      ⟨by linarith only [f],by linarith only [g]⟩⟩

theorem actual_open_cartesian_cube_same_full_cell_volume (a c e L : ℝ) :
    cubeLebesgue.restrict (actualOpenCube a c e L)=cubeLebesgue.restrict (cubeCell a c e L) := by
  unfold cubeLebesgue actualOpenCube cubeCell
  rw [←Measure.prod_restrict,←Measure.prod_restrict,←Measure.prod_restrict,←Measure.prod_restrict]
  rw [restrict_Ioo_eq_restrict_Ioc,restrict_Ioo_eq_restrict_Ioc,restrict_Ioo_eq_restrict_Ioc]

theorem actual_full_cell_sub_closed_cartesian_cube (a c e L : ℝ) :
    cubeCell a c e L⊆actualClosedCube a c e L :=
  Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self

theorem actual_closed_cartesian_cube_compact (a c e L : ℝ) :
    IsCompact (actualClosedCube a c e L) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

theorem actual_cube_axis_affine_line_derivative
    (u : CubePoint→ℝ) (p : CubePoint) (i : Fin 3) (c : ℝ) (d : DifferentiableAt ℝ u p) :
    HasDerivAt (fun t : ℝ=>u (p+(t-c) • cubeCoordinate i)) (chartDirectional (cubeCoordinate i) u p) c := by
  have L := (hasDerivAt_const c p).add
    (((hasDerivAt_id c).sub_const c).smul_const (cubeCoordinate i))
  have fp : p+(c-c) • cubeCoordinate i=p := by simp
  have D : HasFDerivAt u (fderiv ℝ u p) (p+(c-c) • cubeCoordinate i) := fp.symm ▸ d.hasFDerivAt
  have B := D.comp_hasDerivAt c L
  simpa only [Function.comp_def,Pi.add_apply,id_eq,zero_add,one_smul,chartDirectional] using B

#print axioms actual_open_chart_ball_is_cartesian_cube
#print axioms actual_closed_chart_ball_is_cartesian_cube
#print axioms actual_open_cartesian_cube_same_full_cell_volume
#print axioms actual_cube_axis_affine_line_derivative
end
end EMClassification.Tod3.SpinCompactness
