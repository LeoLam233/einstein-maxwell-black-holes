import EINSTEIN_MAXWELL
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Original C30R L5351–5357, same positive oriented four-chart and
same `hodgeTwo` that appears in the physical Maxwell equations.
The metric volume and the raised timelike/spacelike parts cancel
to the true Euclidean center flux, with the minus sign fixed. -/
namespace EMClassification.Tod3.Recovery

open scoped BigOperators

noncomputable section

def mpChartDiagonal (H : ℝ) : Cov2 :=
  fun _=>Matrix.diagonal ![-(H⁻¹)^2,H^2,H^2,H^2]

def timeCovector (i : Ix4) : ℝ := if i=0 then 1 else 0

def electricWedge (d spatial : Ix4→ℝ) (i j : Ix4) : ℝ :=
  d i*spatial j-d j*spatial i

def mpActualFElectric (H : ℝ) (dH : Ix4→ℝ) : Cov2 :=
  fun _ i j => (H⁻¹)^2 * electricWedge timeCovector dH i j

/-- The oriented Euclidean spatial dual, via insertion of the unit
forward time covector in the same four-slot Levi-Civita symbol. -/
def mpEuclideanSpatialDual (dH : Ix4→ℝ) (i j : Ix4) : ℝ :=
  (∑ a,∑ b, leviCivita i j a b * electricWedge timeCovector dH a b)/2

theorem mp_coordinate_sqrt_det (H : ℝ) (h : 0<H) (x : SpaceTimeModel) :
    Real.sqrt (-(mpChartDiagonal H x).det)=H^2 := by
  have e : -(mpChartDiagonal H x).det=(H^2)^2 := by
    simp [mpChartDiagonal,Matrix.det_diagonal,Fin.prod_univ_succ]
    field_simp [h.ne']
  rw [e,Real.sqrt_sq (sq_nonneg _)]

theorem actual_diagonal_raiseTwo {g F : Cov2} {x : SpaceTimeModel} {d : Ix4→ℝ}
    (dg : (g x)⁻¹=Matrix.diagonal d) (i j : Ix4) :
    raiseTwo g F x i j=d i*d j*F x i j := by
  classical
  unfold raiseTwo
  rw [dg]
  simp [Matrix.diagonal_apply,ite_mul,Finset.sum_ite_eq]

theorem mp_chart_exact_inverse (H : ℝ) (hp : 0<H) (x : SpaceTimeModel) :
    (mpChartDiagonal H x)⁻¹=Matrix.diagonal ![-H^2,(H⁻¹)^2,(H⁻¹)^2,(H⁻¹)^2] := by
  let a : Ix4→ℝ := ![-(H⁻¹)^2,H^2,H^2,H^2]
  let b : Ix4→ℝ := ![-H^2,(H⁻¹)^2,(H⁻¹)^2,(H⁻¹)^2]
  have xprod : a*b=1 := by
    funext i
    fin_cases i <;> simp [a,b,Pi.mul_apply] <;> field_simp [hp.ne']
  let U : (Ix4→ℝ)ˣ := ⟨a,b,xprod,by rw [mul_comm,xprod]⟩
  rw [mpChartDiagonal, Matrix.inv_diagonal]
  change Matrix.diagonal (Ring.inverse (↑U : Ix4→ℝ))=Matrix.diagonal (↑(U⁻¹):Ix4→ℝ)
  exact congrArg Matrix.diagonal (Ring.inverse_unit U)

theorem mp_coordinate_raised_electric (H : ℝ) (hp : 0<H) (dH : Ix4→ℝ) (x : SpaceTimeModel)
    (i j : Ix4) :
    raiseTwo (mpChartDiagonal H) (mpActualFElectric H dH) x i j =
      -(H⁻¹)^2 * electricWedge timeCovector dH i j := by
  rw [actual_diagonal_raiseTwo (mp_chart_exact_inverse H hp x)]
  fin_cases i <;> fin_cases j <;>
    simp [mpActualFElectric,electricWedge,timeCovector] <;>
    field_simp [hp.ne']

theorem actual_MP_Hodge_two_same_orientation (H : ℝ) (hp : 0<H) (dH : Ix4→ℝ)
    (x : SpaceTimeModel) (i j : Ix4) :
    hodgeTwo (mpChartDiagonal H) (mpActualFElectric H dH) x i j =
      -mpEuclideanSpatialDual dH i j := by
  unfold hodgeTwo mpEuclideanSpatialDual
  rw [mp_coordinate_sqrt_det H hp]
  simp_rw [mp_coordinate_raised_electric H hp dH,show ∀ a b,
    leviCivita i j a b * (-(H⁻¹)^2*electricWedge timeCovector dH a b) =
      (-(H⁻¹)^2)*(leviCivita i j a b*electricWedge timeCovector dH a b) by intros; ring,
    ←Finset.mul_sum]
  field_simp [hp.ne']

#print axioms mp_coordinate_sqrt_det
#print axioms actual_diagonal_raiseTwo
#print axioms mp_chart_exact_inverse
#print axioms actual_MP_Hodge_two_same_orientation

end
end EMClassification.Tod3.Recovery
