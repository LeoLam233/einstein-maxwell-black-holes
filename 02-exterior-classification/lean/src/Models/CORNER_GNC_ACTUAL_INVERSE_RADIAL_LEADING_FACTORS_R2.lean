import TOD2_CORNER_GNC_ACTUAL_SHEET_NONAFFINITY_R5
import TOD2_CORNER_GNC_ACTUAL_LEADING_RICCI_CONNECTION_ROWS_R3

namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-! Exact original radial inverse and marked leading angular connection.
C30R L2117–L2120 before collecting the products of Taylor vanishing. -/

def gncActualShift2 (h2 h3 g22 g23 g33:ℝ) : ℝ :=
  (g23*h3-g33*h2)/gncScreenDet g22 g23 g33

def gncActualShift3 (h2 h3 g22 g23 g33:ℝ) : ℝ :=
  (g23*h2-g22*h3)/gncScreenDet g22 g23 g33

def gncActualRadialQuadratic (f1 h2 h3 g22 g23 g33:ℝ) : ℝ :=
  -f1-h2*gncActualShift2 h2 h3 g22 g23 g33-h3*gncActualShift3 h2 h3 g22 g23 g33

theorem gnc_actual_inverse_radial_factors
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (D:gncScreenDet (g22 x) (g23 x) (g33 x)≠0) :
    let r := axisRead 1 x
    let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
    let Q := (g x)⁻¹
    Q 1 1=2*κ*r+r^2*gncActualRadialQuadratic (f1 x) (h2 x) (h3 x) (g22 x) (g23 x) (g33 x) ∧
    Q 1 2=r*gncActualShift2 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x) ∧
    Q 1 3=r*gncActualShift3 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x) := by
  let r := axisRead 1 x
  let M := gncMetricMat (r*(-2*κ+r*f1 x)) (r*h2 x) (r*h3 x) (g22 x) (g23 x) (g33 x)
  have Q : M⁻¹=gncInvMat (r*(-2*κ+r*f1 x)) (r*h2 x) (r*h3 x) (g22 x) (g23 x) (g33 x) :=
    gnc_true_matrix_inverse _ _ _ _ _ _ D
  change M⁻¹ 1 1=_ ∧ M⁻¹ 1 2=_ ∧ M⁻¹ 1 3=_
  rw [Q]
  constructor
  · simp [gncInvMat,gncActualRadialQuadratic,gncActualShift2,gncActualShift3,div_eq_mul_inv]
    ring
  · constructor
    · simp [gncInvMat,gncActualShift2,div_eq_mul_inv]
      ring
    · simp [gncInvMat,gncActualShift3,div_eq_mul_inv]
      ring

theorem gnc_actual_radial_factor_chart_partial_tangent
    (u:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (du:DifferentiableAt ℝ u x)
    (i:GIx) (hi:i≠1) :
    chartPartial (fun z=>axisRead 1 z*u z) x i=axisRead 1 x*chartPartial u x i := by
  have H := (axisRead 1).hasFDerivAt.mul du.hasFDerivAt
  change HasFDerivAt (fun z=>axisRead 1 z*u z) _ x at H
  unfold chartPartial
  rw [H.fderiv]
  change axisRead 1 x*fderiv ℝ u x (eAxis i)+u x*axisRead 1 (eAxis i)=_
  simp [axisRead,eAxis,Ne.symm hi]

theorem gnc_actual_upper_radial_connection_exact_main_and_remainder
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (D:gncScreenDet (g22 x) (g23 x) (g33 x)≠0)
    (d2:DifferentiableAt ℝ h2 x) (d3:DifferentiableAt ℝ h3 x)
    (i j:GIx) (hi:i=2∨i=3) (hj:j=2∨j=3) :
    let r := axisRead 1 x
    let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
    let h := fun (a:GIx)=> if a=2 then h2 else h3
    let P := fun k=>chartPartial (fun z=>g z i j) x k
    2*christoffel g x 1 i j=-(P 0+2*κ*r*P 1) +
      r*(chartPartial (h j) x i+chartPartial (h i) x j+
         gncActualShift2 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*gncActualConnectionLowerTerm g x 2 i j+
         gncActualShift3 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*gncActualConnectionLowerTerm g x 3 i j)-
      r^2*gncActualRadialQuadratic (f1 x) (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*P 1 := by
  let r := axisRead 1 x
  let a := fun z=>axisRead 1 z*(-2*κ+axisRead 1 z*f1 z)
  let b := fun z=>axisRead 1 z*h2 z
  let c := fun z=>axisRead 1 z*h3 z
  let g := gncWrittenMetric a b c g22 g23 g33
  let h := fun (a:GIx)=> if a=2 then h2 else h3
  let P := fun k=>chartPartial (fun z=>g z i j) x k
  have E (u v:GIx) (hu:u=2∨u=3) (hv:v=2∨v=3) :
      chartPartial (fun z=>g z 0 u) x v=r*chartPartial (h u) x v := by
    rcases hu with rfl|rfl
    · exact gnc_actual_radial_factor_chart_partial_tangent h2 x d2 v (by rcases hv with rfl|rfl <;> decide)
    · exact gnc_actual_radial_factor_chart_partial_tangent h3 x d3 v (by rcases hv with rfl|rfl <;> decide)
  obtain ⟨R,S,T⟩ := gnc_actual_inverse_radial_factors κ f1 h2 h3 g22 g23 g33 x D
  have H := gnc_written_true_upper_radial_connection a b c g22 g23 g33 x D i j
  dsimp only at H R S T
  have C0 : gncActualConnectionLowerTerm g x 0 i j =
      r*chartPartial (h j) x i+r*chartPartial (h i) x j-P 0 := by
    unfold gncActualConnectionLowerTerm
    rw [E j i hj hi,E i j hi hj]
  change ((g x)⁻¹) 1 1=_ at R
  change ((g x)⁻¹) 1 2=_ at S
  change ((g x)⁻¹) 1 3=_ at T
  change christoffel g x 1 i j=
    (gncActualConnectionLowerTerm g x 0 i j-((g x)⁻¹) 1 1*P 1+
      ((g x)⁻¹) 1 2*gncActualConnectionLowerTerm g x 2 i j+
      ((g x)⁻¹) 1 3*gncActualConnectionLowerTerm g x 3 i j)/2 at H
  change 2*christoffel g x 1 i j=-(P 0+2*κ*r*P 1) +
      r*(chartPartial (h j) x i+chartPartial (h i) x j+
         gncActualShift2 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*gncActualConnectionLowerTerm g x 2 i j+
         gncActualShift3 (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*gncActualConnectionLowerTerm g x 3 i j)-
      r^2*gncActualRadialQuadratic (f1 x) (h2 x) (h3 x) (g22 x) (g23 x) (g33 x)*P 1
  rw [H,R,S,T,C0]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_inverse_radial_factors
#print axioms EMClassification.WedgeEdge.gnc_actual_upper_radial_connection_exact_main_and_remainder
