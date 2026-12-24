import TOD2_WEDGE_ACTUAL_HEIGHT_SINH_DEFORMATION_R3
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! C30R nondegenerate reflection. Read the real radial
tangent of one spacelike comparison graph in its physical
normal (X⁰,X¹) chart. Its X¹ derivative cannot vanish because
the same physical vertical is timelike. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology
noncomputable section

def actualGraphFaceTimeCoordinate (κ : ℝ) (t : ℝ→ℝ) (r : ℝ) : ℝ :=
  r*Real.sinh (κ*t r)

def actualGraphFaceRadialCoordinate (κ : ℝ) (t : ℝ→ℝ) (r : ℝ) : ℝ :=
  r*Real.cosh (κ*t r)

theorem actualGraph_face_same_radial_coordinate_first_jet
    (κ r : ℝ) (t : ℝ→ℝ) (T : DifferentiableAt ℝ t r) :
    let u := κ*t r
    let d := κ*deriv t r
    let A := Real.sinh u+r*Real.cosh u*d
    let B := Real.cosh u+r*Real.sinh u*d
    HasDerivAt (actualGraphFaceTimeCoordinate κ t) A r ∧
      HasDerivAt (actualGraphFaceRadialCoordinate κ t) B r ∧
      actualGraphFaceRadialCoordinate κ t r*B-actualGraphFaceTimeCoordinate κ t r*A=r := by
  intro u d A B
  have D : HasDerivAt (fun x=>κ*t x) d r := T.hasDerivAt.const_mul κ
  have s := (Real.hasDerivAt_sinh u).comp r D
  have c := (Real.hasDerivAt_cosh u).comp r D
  have R := hasDerivAt_id r
  refine ⟨?_,?_,?_⟩
  · convert R.mul s using 1
    · rfl
    · simp only [id_eq,one_mul,A,Function.comp_apply,u]
      ring
  · convert R.mul c using 1
    · rfl
    · simp only [id_eq,one_mul,B,Function.comp_apply,u]
      ring
  · change (r*Real.cosh u)*(Real.cosh u+r*Real.sinh u*d)-
      (r*Real.sinh u)*(Real.sinh u+r*Real.cosh u*d)=r
    calc
      _=r*(Real.cosh u^2-Real.sinh u^2) := by ring
      _=r := by rw [Real.cosh_sq_sub_sinh_sq,mul_one]

theorem actualGraph_face_same_spacelike_tangent_has_nonzero_radial_derivative
    (G : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (κ r : ℝ) (t : ℝ→ℝ)
    (V : G (1,0) (1,0)<0)
    (S : 0<G (deriv (actualGraphFaceTimeCoordinate κ t) r,deriv (actualGraphFaceRadialCoordinate κ t) r)
      (deriv (actualGraphFaceTimeCoordinate κ t) r,deriv (actualGraphFaceRadialCoordinate κ t) r)) :
    deriv (actualGraphFaceRadialCoordinate κ t) r≠0 := by
  intro Z
  let a := deriv (actualGraphFaceTimeCoordinate κ t) r
  have p : (a,(0:ℝ))=a • ((1,0):ℝ×ℝ) := by
    apply Prod.ext <;> simp
  have E : G (a,0) (a,0)=a^2*G (1,0) (1,0) := by
    rw [p]
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  rw [Z] at S
  change 0<G (a,0) (a,0) at S
  exact (not_lt.mpr (E.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) V.le)) S

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_face_same_radial_coordinate_first_jet
#print axioms EMClassification.Tod4.actualGraph_face_same_spacelike_tangent_has_nonzero_radial_derivative
