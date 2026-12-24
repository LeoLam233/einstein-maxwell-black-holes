import C30RSeat03CornerMatrix
import TOD4_HORIZONTAL_SHARP_INVERSE_R3
open Matrix Set
open scoped Matrix BigOperators
namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section

def c30rScreenKilling (y:Fin 2→ℝ) : V4 := ![0,0,y 0,y 1]

def c30rSharpScreen (h:Matrix (Fin 2) (Fin 2) ℝ) (y:Fin 2→ℝ) (d A:ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j=>A*(h i j-d*(h *ᵥ y) i*(h *ᵥ y) j)

/-- Actual rank-one change on the bifurcation angular two-plane. It scales the
Killing direction by q⁻², leaves its orthogonal line unchanged (before the
common conformal factor), and never presumes a diagonal screen chart. -/
theorem c30r_bifurcation_sharp_screen_has_exact_determinant_and_directional_price
    (h:Matrix (Fin 2) (Fin 2) ℝ) (y:Fin 2→ℝ) (ell A:ℝ)
    (hs:h.transpose=h) (h0:0<h 0 0) (hd:0<h.det) (el:0≤ell) (ap:0<A) :
    let b:=y ⬝ᵥ (h *ᵥ y)
    let q:=sharpQ ell (-b)
    let c:=sharpC ell (-b)
    let m:=c30rSharpScreen h y (c/q^2) A
    0≤b ∧ 1≤q ∧ m.transpose=m ∧ m.det=(A^2/q^2)*h.det ∧ 0<m.det ∧
      m *ᵥ y=(A/q^2) • (h *ᵥ y) ∧
      ∀ v:Fin 2→ℝ, ((h *ᵥ y) ⬝ᵥ v)=0 → m *ᵥ v=A • (h *ᵥ v) := by
  intro b q c m
  have sy:h 1 0=h 0 1:=congrArg (fun t:Matrix (Fin 2) (Fin 2) ℝ=>t 0 1) hs
  have id:h 0 0*b=((h 0 0)*(y 0)+(h 0 1)*(y 1))^2 + h.det*(y 1)^2 := by
    simp [b,Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sy];ring
  have pb:0≤b:=by
    have P:0≤h 0 0*b:=id ▸ add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right P h0
  have q1:1≤q:=by change 1≤1-ell*(-b);nlinarith only [mul_nonneg el pb]
  have qp:0<q:=zero_lt_one.trans_le q1
  have qc:q^2-c*b=1:=by change (sharpQ ell (-b))^2-sharpC ell (-b)*b=1; linarith only [sharpQc_identity ell (-b)]
  have rat:1-(c/q^2)*b=1/q^2:=by field_simp [qp.ne'];linarith only [qc]
  have de : m.det=A^2*h.det*(1-c/q^2*b):=by
    simp [m,c30rSharpScreen,b,Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sy]
    ring
  have determinant:m.det=(A^2/q^2)*h.det:=by rw [de,rat];ring
  have applyVec (v:Fin 2→ℝ)(i:Fin 2) :
      (m *ᵥ v) i=A*((h *ᵥ v) i-(c/q^2)*(h *ᵥ y) i*((h *ᵥ y) ⬝ᵥ v)):=by
    simp [m,c30rSharpScreen,Matrix.mulVec,dotProduct,Fin.sum_univ_two];ring
  refine ⟨pb,q1,?_,determinant,determinant ▸ mul_pos (div_pos (sq_pos_of_pos ap) (sq_pos_of_pos qp)) hd,?_,?_⟩
  · ext i j
    have Hij:h j i=h i j:=congrArg (fun t:Matrix (Fin 2) (Fin 2) ℝ=>t i j) hs
    change A*(h j i-_*_*_)=A*(h i j-_*_*_)
    rw [Hij];ring
  · ext i
    rw [applyVec,dotProduct_comm (h *ᵥ y)]
    change A*((h *ᵥ y) i-(c/q^2)*(h *ᵥ y) i*b)=(A/q^2)*(h *ᵥ y) i
    calc
      _=A*(h *ᵥ y) i*(1-c/q^2*b):=by ring
      _=_:=by rw [rat];ring
  · intro v hv;ext i;rw [applyVec,hv];simp

/-- The very same four-dimensional horizontalSharpMetric used in the original
deformation, on the material normal and angular blocks. This is not a second
independently specified end metric. -/
theorem c30r_true_four_matrix_deformation_on_a_material_zero_section_changes_only_its_angular_rank_one_part
    (C:ℝ) (h:Matrix (Fin 2) (Fin 2) ℝ) (y:Fin 2→ℝ) (ell A:ℝ) :
    let g:=c30rRindlerCov C 1 1 h
    let T:=c30rScreenKilling y
    let b:=y ⬝ᵥ (h *ᵥ y)
    sharpNorm g T= -b ∧
    horizontalSharpMetric g T ell A =
      c30rRindlerCov (A*C) 1 1 (c30rSharpScreen h y (sharpC ell (-b)/(sharpQ ell (-b))^2) A) := by
  intro g T b
  have f:sharpNorm g T= -b:=by
    simp [sharpNorm,g,T,c30rRindlerCov,c30rScreenKilling,b,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_four]
  refine ⟨f,?_⟩
  ext i j
  simp only [horizontalSharpMetric,horizontalSharpBase,f,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,rankTerm_slot]
  fin_cases i <;> fin_cases j <;>
    simp [g,T,c30rRindlerCov,c30rSharpScreen,c30rScreenKilling,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Fin.sum_univ_four] <;> ring_nf <;> simp
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_bifurcation_sharp_screen_has_exact_determinant_and_directional_price
#print axioms EMClassification.Tod4.c30r_true_four_matrix_deformation_on_a_material_zero_section_changes_only_its_angular_rank_one_part
