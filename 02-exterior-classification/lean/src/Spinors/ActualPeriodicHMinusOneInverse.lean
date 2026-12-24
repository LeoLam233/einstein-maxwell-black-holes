import integration_tod3.SpinActualPeriodicGraph
import integration_tod3.SpinActualHMinusOneVariational

/-! The actual periodic mean-zero H⁻¹ inverse on the selected one-cell
measure. Unlike the earlier general completed graph inverse, this
statement takes neither a Rellich premise nor a Poincaré premise:
the true smooth graph has already produced its own coercive constant. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

theorem actual_periodic_HMinusOne_inverse
    (T : ℝ) (hT : 0<T) (A : CubePoint→CubeGrad→L[ℝ] CubeGrad)
    (hA : AEStronglyMeasurable A (actualCubePeriodMeasure T))
    (C κ : ℝ) (C₀ : 0≤C) (κ₀ : 0<κ)
    (hC : ∀ᵐ x ∂actualCubePeriodMeasure T,‖A x‖≤C)
    (hEll : ∀ᵐ x ∂actualCubePeriodMeasure T,∀ v : CubeGrad,κ*‖v‖^2≤ inner ℝ (A x v) v)
    (f : PeriodCellScalar T) (F : PeriodCellGradient T) :
    let D := actualPeriodicSmoothCore T
    let μ := actualCubePeriodMeasure T
    ∃! u : ActualPeriodicH1 T,
      (∀ v : ActualPeriodicH1 T,
        (∫ x,inner ℝ (A x (stationaryGraphCompleteGradient D u x))
          (stationaryGraphCompleteGradient D v x) ∂μ) =
        -((∫ x,inner ℝ (f x) (stationaryGraphCompleteScalar D v x) ∂μ)+
          (∫ x,inner ℝ (F x) (stationaryGraphCompleteGradient D v x) ∂μ))) ∧
      ‖u‖≤((1+(3/2)*T^2)/κ)*‖actualHMinusOneLoad μ D f F‖ := by
  let D := actualPeriodicSmoothCore T
  let μ := actualCubePeriodMeasure T
  let d := stationaryGraphCompleteGradient D
  let l := stationaryGraphCompleteScalar D
  let Ac := stationaryGraphL2Coefficient μ A hA C C₀ hC
  let L := actualHMinusOneLoad μ D f F
  let P := Real.sqrt (1+(3/2)*T^2)
  have hP : 0<P := (actualPeriodicH1_poincare T hT).1
  have hPoin : ∀ v : ActualPeriodicH1 T,‖v‖≤P*‖d v‖ := (actualPeriodicH1_poincare T hT).2
  have hEll' (v : PeriodCellGradient T) : κ*‖v‖^2≤ inner ℝ (Ac v) v :=
    stationaryGraphL2Coefficient_elliptic μ A hA C κ C₀ hC hEll v
  have hSq : P^2=1+(3/2)*T^2 := Real.sq_sqrt (by positivity)
  obtain ⟨u,hu,hUnique⟩ := stationaryGraph_meanZero_weak_inverse d Ac P κ hP κ₀ hPoin hEll' L
  have hAc (v w : ActualPeriodicH1 T) :
      inner ℝ (Ac (d v)) (d w)=∫ x,inner ℝ (A x (d v x)) (d w x) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [stationaryGraphL2Coefficient_ae_read μ A hA C C₀ hC (d v)] with x hx
    rw [hx]
  have E (v w : ActualPeriodicH1 T) :
      (∫ x,inner ℝ (A x (d v x)) (d w x) ∂μ)=
        -((∫ x,inner ℝ (f x) (l w x) ∂μ)+(∫ x,inner ℝ (F x) (d w x) ∂μ)) ↔
      inner ℝ (Ac (d v)) (d w)=L w := by
    rw [hAc,actualHMinusOneLoad_read]
  exact ⟨u,⟨fun w=>(E u w).mpr (hu.1 w),hSq ▸ hu.2⟩,
    fun v hv=>hUnique v ⟨fun w=>(E v w).mp (hv.1 w),hSq.symm ▸ hv.2⟩⟩

#print axioms actual_periodic_HMinusOne_inverse
end
end EMClassification.Tod3.SpinWeak
