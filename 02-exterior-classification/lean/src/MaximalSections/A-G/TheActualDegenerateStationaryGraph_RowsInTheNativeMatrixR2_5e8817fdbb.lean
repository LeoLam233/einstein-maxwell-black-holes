import C30RTod5TheSamePhysicalDegenerateStationaryMetricSuppliesItsExactDensityAndBothNativeConormalColumnsR3
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Read the full native normalized graph current from the same real
degenerate metric in stationary angles. The positive \(x\) may be the
true radius coefficient on a rounded cap; the native radial derivative
is still the derivative in the unchanged radial differential. -/
theorem c30rTod5_the_original_degenerate_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
    (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel)
    (Γ x b : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ) (W Y : Fin 2→ℝ)
    (Γ₀ : 0<Γ) (x₀ : 0<x) (γ₀ : 0<γ.det)
    (M : G z=c30rTod5DegenerateStationaryPhysicalMatrix Γ x γ W Y)
    (slope : ∀ i,p z i=if i=0 then b else 0)
    (P : 0<1-x^4*b^2) :
    let d := Real.sqrt γ.det
    let K := d*Real.sqrt Γ/Real.sqrt (1-x^4*b^2)
    stationaryGraphPressure G p z=(1-x^4*b^2)/(Γ*x^2) ∧
    chartVolumeDensity G z=Γ*d ∧
    stationaryGraphSpatialFlux G p z 0=K*x^3*b ∧
    ∀ i : Fin 2,stationaryGraphSpatialFlux G p z i.succ= -K*(W i+Y i/x) := by
  intro d K
  obtain ⟨det0,vol,inv0,inv1⟩ :=
    c30rTod5_the_same_degenerate_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
      Γ x γ W Y Γ₀ x₀ γ₀
  rw [←M] at det0 vol inv0 inv1
  have U : (G z).det<0 := by
    rw [det0]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos Γ₀)) γ₀
  have vv : chartVolumeDensity G z=Γ*d := by
    unfold chartVolumeDensity
    rw [abs_of_neg U,vol]
  have q00 : ((G z)⁻¹) 0 0=(-1)/(Γ*x^2) := inv0 0
  have q01 : ((G z)⁻¹) 0 1=0 := inv1 0
  have q10 : ((G z)⁻¹) 1 0=0 := inv0 1
  have q11 : ((G z)⁻¹) 1 1=x^2/Γ := inv1 1
  have row (i : Ix4) : (∑ j:Ix3,((G z)⁻¹) i j.succ*p z j)=((G z)⁻¹) i 1*b := by
    simp [Fin.sum_univ_three,slope]
  have ps : stationaryGraphPressure G p z=(1-x^4*b^2)/(Γ*x^2) := by
    change 0-((G z)⁻¹) 0 0+2*(∑ i:Ix3,((G z)⁻¹) 0 i.succ*p z i)-
      (∑ i:Ix3,∑ j:Ix3,((G z)⁻¹) i.succ j.succ*p z i*p z j)=_
    have L : (∑ i:Ix3,∑ j:Ix3,((G z)⁻¹) i.succ j.succ*p z i*p z j)=((G z)⁻¹) 1 1*b^2 := by
      simp [Fin.sum_univ_three,slope,pow_two,mul_assoc]
    rw [row,L,q00,q01,q11]
    field_simp [Γ₀.ne',x₀.ne']
    ring
  let a := Real.sqrt Γ
  let r := Real.sqrt (1-x^4*b^2)
  have ap : 0<a := Real.sqrt_pos.2 Γ₀
  have rp : 0<r := Real.sqrt_pos.2 P
  have press : Real.sqrt (stationaryGraphPressure G p z)=r/(a*x) := by
    rw [ps,Real.sqrt_div P.le,Real.sqrt_mul Γ₀.le,Real.sqrt_sq x₀.le]
  have fld (i : Ix3) : stationaryGraphSpatialFlux G p z i=
      Γ*d*(((G z)⁻¹) i.succ 1*b-((G z)⁻¹) i.succ 0)/(r/(a*x)) := by
    rw [stationaryGraphFlux_original_formula G p z i U,vol,row,press]
  refine ⟨ps,vv,?_ ,?_⟩
  · rw [fld]
    change Γ*d*(((G z)⁻¹) 1 1*b-((G z)⁻¹) 1 0)/(r/(a*x))=_
    rw [q11,q10]
    change Γ*d*(x^2/Γ*b-0)/(r/(a*x))=(d*a/r)*x^3*b
    field_simp [Γ₀.ne',x₀.ne',ap.ne',rp.ne']
    ring
  · intro i
    have r1 : ((G z)⁻¹) i.succ.succ 1=0 := by
      fin_cases i
      · exact inv1 2
      · exact inv1 3
    have r0 : ((G z)⁻¹) i.succ.succ 0=(x*W i+Y i)/(Γ*x^2) := by
      fin_cases i
      · exact inv0 2
      · exact inv0 3
    rw [fld,r1,r0]
    change Γ*d*(0*b-(x*W i+Y i)/(Γ*x^2))/(r/(a*x))= -(d*a/r)*(W i+Y i/x)
    field_simp [Γ₀.ne',x₀.ne',ap.ne',rp.ne']
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_degenerate_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current