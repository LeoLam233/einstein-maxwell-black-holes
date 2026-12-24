import integration_tod3.RestActualLapseEllipticAtMaximum

/-! The same written physical elliptic operator is linear on
two true smooth germs. Used to test an actual numerical lapse
against the smooth exponential barrier, without adding a
false derivative or changing the physical metric. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_lapse_actual_written_operator_add_const_mul
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ)
    (u v : SpaceModel→ℝ) (c : ℝ) (x : SpaceModel)
    (U : ContDiffAt ℝ ∞ u x) (V : ContDiffAt ℝ ∞ v x) :
    restMassLapseWrittenOperator A b (fun z=>u z+c*v z) x=
      restMassLapseWrittenOperator A b u x+c*restMassLapseWrittenOperator A b v x := by
  let H := fun z=>u z+c*v z
  have DU := (U.of_le (by simp : (1:WithTop ENat)≤∞)).eventually (by simp)
  have DV := (V.of_le (by simp : (1:WithTop ENat)≤∞)).eventually (by simp)
  have F (z : SpaceModel) (U' : DifferentiableAt ℝ u z) (V' : DifferentiableAt ℝ v z) (j : Ix3) :
      normCutSpatialPartial H z j=
        normCutSpatialPartial u z j+c*normCutSpatialPartial v z j := by
    have D := U'.hasFDerivAt.add (V'.hasFDerivAt.const_mul c)
    change HasFDerivAt H _ z at D
    unfold normCutSpatialPartial
    rw [D.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  have e (j : Ix3) : (fun z=>normCutSpatialPartial H z j)=ᶠ[𝓝 x]
      (fun z=>normCutSpatialPartial u z j+c*normCutSpatialPartial v z j) := by
    filter_upwards [DU,DV] with z zu zv
    exact F z (zu.differentiableAt (by simp)) (zv.differentiableAt (by simp)) j
  have S (i j : Ix3) : restMassLapseSpatialSecond H x i j=
      restMassLapseSpatialSecond u x i j+c*restMassLapseSpatialSecond v x i j := by
    have Du : DifferentiableAt ℝ (fun z=>normCutSpatialPartial u z j) x :=
      (((U.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp))
    have Dv : DifferentiableAt ℝ (fun z=>normCutSpatialPartial v z j) x :=
      (((V.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp))
    have T := Du.hasFDerivAt.add (Dv.hasFDerivAt.const_mul c)
    change HasFDerivAt (fun z=>normCutSpatialPartial u z j+c*normCutSpatialPartial v z j) _ x at T
    unfold restMassLapseSpatialSecond
    change fderiv ℝ (fun z=>normCutSpatialPartial H z j) x (endUnitAxis i)=_
    rw [(e j).fderiv_eq,T.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,normCutSpatialPartial]
  change restMassLapseWrittenOperator A b H x=_
  unfold restMassLapseWrittenOperator
  simp_rw [S,F x (U.differentiableAt (by simp)) (V.differentiableAt (by simp)),Fin.sum_univ_three]
  ring

#print axioms rest_mass_lapse_actual_written_operator_add_const_mul
end
end EMClassification.Tod3.RestHarmonic
