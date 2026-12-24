import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CURRENT_COVARIANCE_R3
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_FLUX_DERIVATIVE_R4
import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_SYMBOL_DENSITY_R2

/-! The derivative of the actual nonlinear normalized current
is exactly the same induced inverse used in the physical
variational inverse. The ratio of induced to fixed volume is
kept explicit, including where the stationary field is spacelike. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open scoped BigOperators
noncomputable section

theorem actualFilling_true_normalized_current_directional_derivative
    (G : Cov2) (x : SpaceTimeModel) (p a : SpaceModel) (i : Ix3)
    (h₀ : Matrix Ix3 Ix3 ℝ) (ref : 0<h₀.det)
    (neg : (G x).det<0) (sym : ((G x)⁻¹).transpose=(G x)⁻¹)
    (P₀ : 0<stationaryGraphPressure G (fun _ i=>p i) x)
    (hP : 0<(actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G x) p)).det) :
    let P := stationaryGraphPressure G (fun _ i=>p i) x
    let h := actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G x) p)
    let w := Real.sqrt h.det/Real.sqrt h₀.det*P⁻¹
    HasDerivAt (fun t=>actualFillingFixedDensityGraphCurrent G (actualFillingGraphDirectionalSlope p a t) x h₀ i)
      (∑ j : Ix3,w*(h⁻¹) i j*a j) 0 := by
  intro P h w
  let Q := (G x)⁻¹
  let b := fun i : Ix3=>(∑ j : Ix3,Q i.succ j.succ*p j)-Q i.succ 0
  let q := fun j : Ix3=>Q i.succ j.succ+b i*b j/P
  let m := Real.sqrt (-(G x).det)/Real.sqrt P
  have D := (actualFilling_stationary_graph_flux_physical_derivative G x p a i neg sym P₀).div_const
    (Real.sqrt h₀.det)
  have hN : Real.sqrt h.det≠0 := (Real.sqrt_pos.mpr hP).ne'
  have h₀N : Real.sqrt h₀.det≠0 := (Real.sqrt_pos.mpr ref).ne'
  have E (j : Ix3) : m*q j/Real.sqrt h.det=P⁻¹*(h⁻¹) i j :=
    actualFilling_stationary_symbol_with_same_sheared_density G (fun _ i=>p i) x neg sym P₀ i j
  have e (j : Ix3) : (m/Real.sqrt h₀.det)*q j=w*(h⁻¹) i j := by
    have hE := (div_eq_iff hN).mp (E j)
    unfold w
    field_simp [h₀N]
    linear_combination hE
  have H : (m*(∑ j : Ix3,q j*a j))/Real.sqrt h₀.det=∑ j : Ix3,w*(h⁻¹) i j*a j := by
    calc
      _ = (m/Real.sqrt h₀.det)*(∑ j : Ix3,q j*a j) := by ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [←mul_assoc,e]
  change HasDerivAt (fun t=>actualFillingFixedDensityGraphCurrent G
      (actualFillingGraphDirectionalSlope p a t) x h₀ i) _ 0 at D
  rwa [H] at D

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_true_normalized_current_directional_derivative
