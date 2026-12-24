import C30RTod5TheTrueCommonStationaryPeriodAveragesAnyPositiveSmoothAngularScalarOnItsOriginalMeasuredComponentR2
import Mathlib.MeasureTheory.Integral.Prod

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- No derivative of an independently chosen density is needed: exact
Fubini for the finite original stationary interval preserves every
genuine adjoint test on the same measured angle. -/
theorem c30rTod5_the_same_finite_stationary_time_average_preserves_all_true_angular_test_equations
    {Y:Type*}[TopologicalSpace Y][CompactSpace Y][MeasurableSpace Y][BorelSpace Y]
    [SecondCountableTopology Y]
    (μ:Measure Y)[IsFiniteMeasure μ](P:ℝ→Y→Y)(T:ℝ)(Tp:0<T)
    (Pc:Continuous (fun w:ℝ×Y=>P w.1 w.2))
    (f q:Y→ℝ)(fc:Continuous f)(qc:Continuous q)
    (zero:∀t∈Ioc 0 T,∫y,f (P t y)*q y ∂μ=0):
    ∫y,c30rTod5ActualPositivePeriodAngularMean P T f y*q y ∂μ=0 := by
  classical
  let ν:Measure ℝ:=volume.restrict (Ioc 0 T)
  letI:IsFiniteMeasure ν:=isFiniteMeasure_restrict.2 (measure_Ioc_lt_top (μ:=(volume:Measure ℝ))).ne
  let F:ℝ×Y→ℝ:=fun w=>f (P w.1 w.2)*q w.2
  have FC:Continuous F:=(fc.comp Pc).mul (qc.comp continuous_snd)
  obtain ⟨B,hB⟩:=(isCompact_univ (X:=Y)).exists_bound_of_continuousOn fc.continuousOn
  obtain ⟨C,hC⟩:=(isCompact_univ (X:=Y)).exists_bound_of_continuousOn qc.continuousOn
  have Fint:Integrable F (ν.prod μ):=(integrable_const (max 0 B*max 0 C)).mono' FC.aestronglyMeasurable
    (Eventually.of_forall fun w=>by
      rw [show ‖F w‖=‖f (P w.1 w.2)‖*‖q w.2‖ from norm_mul _ _]
      exact mul_le_mul ((hB _ (mem_univ _)).trans (le_max_right _ _))
        ((hC _ (mem_univ _)).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
  have row(t:ℝ)(ht:t∈Ioc 0 T):∫y,F (t,y) ∂μ=0:=zero t ht
  have H:(∫y,∫t,F (t,y) ∂ν ∂μ)=0:=by
    rw [←integral_prod_symm F Fint,integral_prod F Fint]
    exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioc).mono row)
  have rewrite(y:Y):(∫t,F (t,y) ∂ν)=
      (∫ t in (0:ℝ)..T,f (P t y))*q y:=by
    change (∫t in Ioc (0:ℝ) T,f (P t y)*q y)=_
    rw [←intervalIntegral.integral_of_le Tp.le,intervalIntegral.integral_mul_const]
  simp_rw [rewrite] at H
  change (∫y,((∫ t in (0:ℝ)..T,f (P t y))/T)*q y ∂μ)=0
  have g:(fun y=>((∫ t in (0:ℝ)..T,f (P t y))/T)*q y)=
    fun y=>T⁻¹*((∫ t in (0:ℝ)..T,f (P t y))*q y):=by
    funext y
    ring
  rw [g,integral_const_mul,H,mul_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_finite_stationary_time_average_preserves_all_true_angular_test_equations