import TOD4_TOD5_GRAPH_ACTUAL_DEGENERATE_GRAPH_COROTATION_KEEPS_SAME_ANGULAR_METRIC_AND_TRUE_VERTICAL_R3
import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_TIME_BLOCK_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Literal block on the genuine written first column of a
native model. The remaining rows retain their native order. -/
def actualGraphOneAxisBlock {n : ℕ} (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j=>Fin.cases (Fin.cases c (fun _=>0) j)
    (fun a=>Fin.cases 0 (fun b=>B a b) j) i

theorem actualGraph_one_axis_block_exact_determinant {n : ℕ} (c : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (actualGraphOneAxisBlock c B).det=c*B.det := by
  let A := actualGraphOneAxisBlock c B
  change A.det=c*B.det
  have H : A 0 0=c := rfl
  have Z (j : Fin n) : A 0 j.succ=0 := rfl
  have C : A.submatrix Fin.succ Fin.succ=B := rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [H,Z,C]

/-- Angular vectors acquire the original `-zW dy` radial
shear; the time column is not sheared. -/
def actualGraphCorotatingDegenerateSpatialShear (z : ℝ) (W : Fin 2→ℝ) : Matrix Ix3 Ix3 ℝ :=
  Matrix.of fun i j=>Fin.cases (Fin.cases 1 (fun _=>0) j)
    (fun a : Fin 2=>Fin.cases (-z*W a) (fun b=> (1 : Matrix (Fin 2) (Fin 2) ℝ) a b) j) i

theorem actualGraph_corotating_degenerate_radial_angular_shear_has_exact_unit_det
    (z : ℝ) (W : Fin 2→ℝ) : (actualGraphCorotatingDegenerateSpatialShear z W).det=1 := by
  let A := actualGraphCorotatingDegenerateSpatialShear z W
  change A.det=1
  have H : A 0 0=1 := rfl
  have Z (j : Fin 2) : A 0 j.succ=0 := rfl
  have C : A.submatrix Fin.succ Fin.succ=1 := rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [H,Z,C]

/-- The corotated physical model, in the native (time, radial,
two angular) ordering. At fixed transverse point the only
time dependence is the exact volume-preserving angular shear. -/
def actualGraphCorotatingDegenerateModelMatrix
    (a : ℝ) (B : Matrix Ix3 Ix3 ℝ) (W : Fin 2→ℝ) (z : ℝ) : Matrix Ix4 Ix4 ℝ :=
  let J := actualGraphCorotatingDegenerateSpatialShear z W
  actualGraphOneAxisBlock a (J.transpose*B*J)

set_option maxHeartbeats 5700000 in
theorem actualGraph_corotating_degenerate_model_keeps_the_original_density_and_the_unshifted_inverse_time_column
    (a : ℝ) (B : Matrix Ix3 Ix3 ℝ) (W : Fin 2→ℝ) (z : ℝ) (a₀ : a≠0) (B₀ : B.det≠0) :
    let G := actualGraphCorotatingDegenerateModelMatrix a B W z
    G.det=a*B.det∧(G⁻¹) 0 0=a⁻¹∧∀ i : Ix3,(G⁻¹) i.succ 0=0 := by
  intro G
  let J := actualGraphCorotatingDegenerateSpatialShear z W
  have U := actualGraph_corotating_degenerate_radial_angular_shear_has_exact_unit_det z W
  have d : G.det=a*B.det := by
    change (actualGraphOneAxisBlock a (J.transpose*B*J)).det=_
    rw [actualGraph_one_axis_block_exact_determinant,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    change _ * ((actualGraphCorotatingDegenerateSpatialShear z W).det*B.det*
      (actualGraphCorotatingDegenerateSpatialShear z W).det)=_
    rw [U,one_mul,mul_one]
  have dn : G.det≠0 := by rw [d]; exact mul_ne_zero a₀ B₀
  have eq : G⁻¹*G=1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr dn)
  have Z (i : Ix3) : G i.succ 0=0 := rfl
  have A : G 0 0=a := rfl
  have L (i : Ix4) : (G⁻¹) i 0*a=(1:Matrix Ix4 Ix4 ℝ) i 0 := by
    have Q := congrArg (fun C : Matrix Ix4 Ix4 ℝ=>C i 0) eq
    change (∑ j : Ix4,(G⁻¹) i j*G j 0)=_ at Q
    rw [Fin.sum_univ_succ] at Q
    simpa [A,Z] using Q
  refine ⟨d,?_,?_⟩
  · have Q : (G⁻¹) 0 0*a=1 := by simpa only [Matrix.one_apply_eq] using L 0
    calc
      (G⁻¹) 0 0=((G⁻¹) 0 0*a)*a⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ a₀,mul_one]
      _=a⁻¹ := by rw [Q,one_mul]
  · intro i
    have Q : (G⁻¹) i.succ 0*a=0 := by
      simpa only [Matrix.one_apply_ne (Fin.succ_ne_zero i)] using L i.succ
    exact (mul_eq_zero.mp Q).resolve_right a₀

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_one_axis_block_exact_determinant
#print axioms EMClassification.Tod4.actualGraph_corotating_degenerate_radial_angular_shear_has_exact_unit_det
#print axioms EMClassification.Tod4.actualGraph_corotating_degenerate_model_keeps_the_original_density_and_the_unshifted_inverse_time_column
