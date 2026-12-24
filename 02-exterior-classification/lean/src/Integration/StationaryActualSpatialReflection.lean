import integration_tod3.StationaryActualTimeChartBasis

/-! Spatial sign reversal for matching the physical orientation of
the original DOC. This changes one genuine spatial coordinate and
never reverses the stationary time field. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def spatialAxisSign (i : Ix4) : ℝ := if i=(1:Ix4) then -1 else 1

def spatialAxisReflectionLinear : SpaceTimeModel ≃ₗ[ℝ] SpaceTimeModel where
  toFun y := WithLp.toLp 2 (fun i=>spatialAxisSign i*y i)
  invFun y := WithLp.toLp 2 (fun i=>spatialAxisSign i*y i)
  left_inv y := by
    ext i
    change spatialAxisSign i*(spatialAxisSign i*y i)=y i
    unfold spatialAxisSign
    split <;> ring
  right_inv y := by
    ext i
    change spatialAxisSign i*(spatialAxisSign i*y i)=y i
    unfold spatialAxisSign
    split <;> ring
  map_add' y z := by
    ext i
    change spatialAxisSign i*(y i+z i)=spatialAxisSign i*y i+spatialAxisSign i*z i
    ring
  map_smul' r y := by
    ext i
    change spatialAxisSign i*(r*y i)=r*(spatialAxisSign i*y i)
    ring

def spatialAxisReflection : SpaceTimeModel ≃L[ℝ] SpaceTimeModel :=
  spatialAxisReflectionLinear.toContinuousLinearEquiv

theorem actual_spatialAxisReflection_axis0 : spatialAxisReflection (eAxis 0)=eAxis 0 := by
  ext i
  change spatialAxisSign i*(if i=(0:Ix4) then (1:ℝ) else 0)=_
  fin_cases i <;> norm_num [spatialAxisSign,eAxis]

theorem actual_spatialAxisReflection_time (x : SpaceTimeModel) :
    axisRead 0 (spatialAxisReflection x)=axisRead 0 x := by
  change spatialAxisSign 0*x 0=x 0
  norm_num [spatialAxisSign]

theorem actual_spatialAxisReflection_translate (y : SpaceTimeModel) (t : ℝ) :
    spatialAxisReflection (y+t • eAxis 0)=spatialAxisReflection y+t • eAxis 0 := by
  rw [map_add,map_smul,actual_spatialAxisReflection_axis0]

theorem actual_spatialAxisReflection_jacobian (x : SpaceTimeModel) :
    actualChartJacobian spatialAxisReflection x=Matrix.diagonal spatialAxisSign := by
  ext a b
  have H : DifferentiableAt ℝ spatialAxisReflection x := spatialAxisReflection.differentiableAt
  have read := actual_axis_jacobian spatialAxisReflection x H a b
  have dif := congrArg (fun T : SpaceTimeModel→L[ℝ] SpaceTimeModel=>T (eAxis b) a)
    (spatialAxisReflection.toContinuousLinearMap.hasFDerivAt (x:=x)).fderiv
  refine read.trans (dif.trans ?_)
  change spatialAxisSign a*(if a=b then (1:ℝ) else 0)=_
  by_cases eq : a=b
  · subst b
    simp
  · simp [eq]

theorem actual_spatialAxisReflection_negativeJacobian (x : SpaceTimeModel) :
    (actualChartJacobian spatialAxisReflection x).det= -1 := by
  rw [actual_spatialAxisReflection_jacobian,Matrix.det_diagonal,Fin.prod_univ_four]
  norm_num [spatialAxisSign]

theorem actual_chartJacobian_comp
    (f k : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f (k x)) (hk : DifferentiableAt ℝ k x) :
    actualChartJacobian (fun y=>f (k y)) x=
      actualChartJacobian f (k x)*actualChartJacobian k x := by
  ext a b
  have h := actual_scalarChartPartial_comp k (fun y=>f y a) x b hk
    ((axisRead a).differentiableAt.comp _ hf)
  change actualChartJacobian (fun y=>f (k y)) x a b=
    ∑ i,actualChartJacobian k x i b*actualChartJacobian f (k x) a i at h
  rw [h,Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _
  ring

theorem actual_reflect_writtenJacobian
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (h : DifferentiableAt ℝ f (spatialAxisReflection x)) :
    (actualChartJacobian (fun y=>f (spatialAxisReflection y)) x).det=
      -(actualChartJacobian f (spatialAxisReflection x)).det := by
  rw [actual_chartJacobian_comp f spatialAxisReflection x h spatialAxisReflection.differentiableAt,
    Matrix.det_mul,actual_spatialAxisReflection_negativeJacobian]
  ring

#print axioms actual_spatialAxisReflection_translate
#print axioms actual_spatialAxisReflection_negativeJacobian
#print axioms actual_reflect_writtenJacobian
end
end EMClassification.Tod3.ChartCovariance

