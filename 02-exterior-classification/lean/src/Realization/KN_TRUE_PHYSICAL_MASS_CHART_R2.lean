import TOD2_REALIZATION_KN_MASS_SCALE_TRUE_MATRIX_MODEL_R3
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_REGULAR_R10
import TOD2_REALIZATION_KN_PHYSICAL_SCALING_ELECTROVAC_R3

/-! The mass-units map of C30R L5489–5497 is the exact affine
physical map on the original oriented written charts. It sends
the whole exterior (not just a germ), has positive real Jacobian,
and pulls back exactly the original physical-mass metric. -/
namespace EMClassification.KNConverse
open Set Function
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def knMassUnitsChart (M:ℝ) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  (axisRead 0).smulRight (M⁻¹ • eAxis 0)+(axisRead 1).smulRight (M⁻¹ • eAxis 1)+
    (axisRead 2).smulRight (eAxis 2)+(axisRead 3).smulRight (eAxis 3)

theorem kn_mass_units_actual_axis_read (M:ℝ) (x:SpaceTimeModel) (i:Ix4) :
    axisRead i (knMassUnitsChart M x)=(if i=0 ∨ i=1 then M⁻¹ else 1)*axisRead i x := by
  fin_cases i <;> simp [knMassUnitsChart,axisRead,eAxis,smul_eq_mul,mul_comm]

theorem kn_mass_units_actual_oriented_exterior (P:Parameters) :
    MapsTo (knMassUnitsChart P.M) (actualKNPositiveOrientationBox (outer P))
      (actualKNPositiveOrientationBox (outer (knUnitMassParams P))) := by
  intro x hx
  change outer (knUnitMassParams P)<axisRead 1 (knMassUnitsChart P.M x)∧
    axisRead 2 (knMassUnitsChart P.M x)∈Ioo (-1:ℝ) 1
  rw [kn_mass_units_actual_axis_read P.M x 1,kn_mass_units_actual_axis_read P.M x 2]
  change outer P<axisRead 1 x ∧ axisRead 2 x∈Ioo (-1:ℝ) 1 at hx
  refine ⟨?_,by simpa using hx.2⟩
  simpa [div_eq_mul_inv,mul_comm] using (kn_physical_unit_mass_scaling_full_exterior P _).1 hx.1

theorem kn_mass_units_actual_jacobian (M:ℝ) (x:SpaceTimeModel) :
    actualChartJacobian (knMassUnitsChart M) x=knPhysicalMassScaleJacobian M := by
  ext i j
  let f := (axisRead i).comp (knMassUnitsChart M)
  change fderiv ℝ (f:SpaceTimeModel→ℝ) x (eAxis j)=_
  rw [f.hasFDerivAt.fderiv]
  change axisRead i (knMassUnitsChart M (eAxis j))=_
  rw [kn_mass_units_actual_axis_read]
  fin_cases i <;> fin_cases j <;> simp [axisRead,eAxis,knPhysicalMassScaleJacobian]

theorem kn_mass_units_actual_jacobian_positive (M:ℝ) (M0:0<M) (x:SpaceTimeModel) :
    0<(actualChartJacobian (knMassUnitsChart M) x).det := by
  rw [kn_mass_units_actual_jacobian]
  unfold knPhysicalMassScaleJacobian
  rw [Matrix.det_diagonal,Fin.prod_univ_four]
  simpa using mul_pos (inv_pos.mpr M0) (inv_pos.mpr M0)

theorem kn_mass_units_pullback_is_same_original_metric (P:Parameters) :
    actualCoordinatePull (knMassUnitsChart P.M)
      (knScaleWrittenTensor (P.M^2) (actualKNWrittenMetric (knUnitMassParams P)))=
        actualKNWrittenMetric P := by
  funext x
  let q := knUnitMassParams P
  let f := knMassUnitsChart P.M
  let r := axisRead 1 (f x)
  let s := actualKNWrittenS x
  have rq : axisRead 1 x=P.M*r := by
    unfold r f
    rw [kn_mass_units_actual_axis_read]
    simp only [or_true,ite_true]
    field_simp [P.mass_pos.ne']
  have sq : actualKNWrittenS (f x)=s := by
    unfold f s actualKNWrittenS
    rw [kn_mass_units_actual_axis_read]
    simp
  unfold actualCoordinatePull knScaleWrittenTensor
  rw [kn_mass_units_actual_jacobian,Matrix.mul_smul,Matrix.smul_mul]
  change (P.M^2) •
      ((knPhysicalMassScaleJacobian P.M).transpose*
        knSamePhysicalMetric (radialA q r) q.spin (actualKNWrittenS (f x)) (radialDelta q r)
          (sigma q r (actualKNWrittenS (f x)))*knPhysicalMassScaleJacobian P.M)=
    knSamePhysicalMetric (radialA P (axisRead 1 x)) P.spin s
      (radialDelta P (axisRead 1 x)) (sigma P (axisRead 1 x) s)
  rw [sq,rq]
  exact kn_physical_mass_scaled_same_original_KN_metric P r s

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_mass_units_actual_axis_read
#print axioms EMClassification.KNConverse.kn_mass_units_actual_oriented_exterior
#print axioms EMClassification.KNConverse.kn_mass_units_actual_jacobian
#print axioms EMClassification.KNConverse.kn_mass_units_actual_jacobian_positive
#print axioms EMClassification.KNConverse.kn_mass_units_pullback_is_same_original_metric
