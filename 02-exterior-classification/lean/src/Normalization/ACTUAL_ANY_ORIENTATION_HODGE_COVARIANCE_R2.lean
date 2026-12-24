import integration_tod3.StationaryActualCoordinateEM

/-! A signed actual readout for an arbitrary regular physical
chart. Its fixed sign does not change the Maxwell equation. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_hodge_pull_with_original_chart_sign
    (g F:Cov2) (f:SpaceTimeModel→SpaceTimeModel) (x:SpaceTimeModel) (s:ℝ)
    (S:s=1∨s= -1) (N:(g (f x)).det<0) (Jpos:0<s*(actualChartJacobian f x).det) (i j:Ix4) :
    hodgeTwo (actualCoordinatePull f g) (actualCoordinatePull f F) x i j=
      actualCoordinatePull f (fun y=>s • hodgeTwo g F y) x i j := by
  let G:=actualCoordinatePull f g
  let B:=actualCoordinatePull f F
  let J:=actualChartJacobian f x
  have J0 : IsUnit J.det := isUnit_iff_ne_zero.mpr (fun Z=>by
    change 0<s*J.det at Jpos
    rw [Z,mul_zero] at Jpos
    exact (lt_irrefl 0 Jpos))
  have NG := actual_coordinatePull_negative_det g f x N J0
  have P := Tod4.physicalPointDual_covariant (g (f x)) (G x) (F (f x)) (B x) J 1 s (Or.inl rfl) S
    N NG rfl rfl (by simpa only [one_mul] using Jpos)
  have Old : Tod4.physicalPointDual (g (f x)) (F (f x)) s=s • hodgeTwo g F (f x) := by
    ext a b
    simpa only [Matrix.smul_apply,smul_eq_mul] using
      Tod4.physicalPointDual_eq_coord g F (f x) s a b
  have W := congrArg (fun M:Mat=>M i j) P
  rw [Old,Tod4.physicalPointDual_eq_coord G B x 1 i j,one_mul] at W
  exact W

theorem norm_actual_constant_sign_exteriorDerivative
    (F:Cov2) (x:SpaceTimeModel) (s:ℝ)
    (D:∀i j:Ix4,DifferentiableAt ℝ (fun y=>F y i j) x) (i j k:Ix4) :
    exteriorDerivative (fun y=>s • F y) x i j k=s*exteriorDerivative F x i j k := by
  have p (a b c:Ix4) :
      chartPartial (fun y=>(s • F y) a b) x c=s*chartPartial (fun y=>F y a b) x c := by
    simp only [Matrix.smul_apply,smul_eq_mul]
    unfold chartPartial
    rw [((D a b).hasFDerivAt.const_mul s).fderiv]
    rfl
  unfold exteriorDerivative
  rw [p,p,p]
  ring

end
end EMClassification.Tod3.ChartCovariance
#print axioms EMClassification.Tod3.ChartCovariance.norm_actual_hodge_pull_with_original_chart_sign
#print axioms EMClassification.Tod3.ChartCovariance.norm_actual_constant_sign_exteriorDerivative

