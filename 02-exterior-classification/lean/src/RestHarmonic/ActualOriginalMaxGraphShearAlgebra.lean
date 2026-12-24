import integration_tod3.RestActualOriginalGraphTimeShear
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3
import Mathlib.Tactic.NoncommRing

/-! The true maximal graph flux does not change its spatial
coordinate slots under the actual adaptation t→t+v(x). The
matrix algebra is valid including in the ergoregion, where the
rest f,γ reduction is unavailable. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_graph_shear_inverse (d : Ix3→ℝ) :
    normRestStationaryShear (-d)*normRestStationaryShear d=1 := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [normRestStationaryShear,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
  all_goals
    intro h
    first | exact (Fin.succ_ne_zero _ h).elim | exact (Fin.succ_ne_zero _ h.symm).elim

theorem rest_mass_actual_graph_shear_generic_inverse
    (G : Matrix Ix4 Ix4 ℝ) (D : IsUnit G.det) (d : Ix3→ℝ) :
    ((normRestStationaryShear d).transpose*G*normRestStationaryShear d)⁻¹=
      normRestStationaryShear (-d)*G⁻¹*(normRestStationaryShear (-d)).transpose := by
  let A := normRestStationaryShear d
  let B := normRestStationaryShear (-d)
  have BA : B*A=1 := rest_mass_actual_graph_shear_inverse d
  have AB : A*B=1 := by simpa only [neg_neg] using rest_mass_actual_graph_shear_inverse (-d)
  have H : B.transpose*A.transpose=1 := by rw [←Matrix.transpose_mul,AB,Matrix.transpose_one]
  apply Matrix.inv_eq_left_inv
  change (B*G⁻¹*B.transpose)*(A.transpose*G*A)=1
  calc
    _=B*(G⁻¹*(B.transpose*A.transpose)*G)*A := by noncomm_ring
    _=_ := by rw [H,mul_one,Matrix.nonsing_inv_mul _ D,mul_one,BA]

theorem rest_mass_actual_graph_generic_shear_conormal_and_volume
    (G : Matrix Ix4 Ix4 ℝ) (D : IsUnit G.det) (d : Ix3→ℝ) :
    let A := normRestStationaryShear d
    let B := A.transpose*G*A
    let l := actualFillingTimeGraphConormal d
    B.det=G.det ∧ B⁻¹ 0 0=l ⬝ᵥ (G⁻¹.mulVec l) ∧
      ∀ i : Ix3,B⁻¹ i.succ 0=(G⁻¹.mulVec l) i.succ := by
  let A := normRestStationaryShear d
  let B := A.transpose*G*A
  let S := normRestStationaryShear (-d)
  let l := actualFillingTimeGraphConormal d
  have D₁ : B.det=G.det := by
    unfold B A
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,norm_rest_actual_shear_det,one_mul,mul_one]
  have J : B⁻¹=S*G⁻¹*S.transpose := rest_mass_actual_graph_shear_generic_inverse G D d
  have n (i : Ix4) : S 0 i=l i := by
    refine Fin.cases ?_ (fun j=>?_) i <;> rfl
  have M (i : Ix4) : ((S*G⁻¹)*S.transpose) i 0=(S *ᵥ (G⁻¹ *ᵥ l)) i := by
    rw [mul_assoc,Matrix.mul_apply,Matrix.mulVec,dotProduct]
    simp_rw [Matrix.mul_apply,Matrix.transpose_apply,n]
    rfl
  refine ⟨D₁,?_,?_⟩
  · change B⁻¹ 0 0=l ⬝ᵥ (G⁻¹ *ᵥ l)
    rw [J,M]
    unfold Matrix.mulVec dotProduct
    simp_rw [n]
  · intro i
    change B⁻¹ i.succ 0=(G⁻¹ *ᵥ l) i.succ
    rw [J,M]
    let Q := G⁻¹ *ᵥ l
    change (S *ᵥ Q) i.succ=Q i.succ
    simp [S,normRestStationaryShear,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

#print axioms rest_mass_actual_graph_shear_inverse
#print axioms rest_mass_actual_graph_shear_generic_inverse
#print axioms rest_mass_actual_graph_generic_shear_conormal_and_volume
end
end EMClassification.Tod3.RestHarmonic
