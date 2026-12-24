import TOD4_GRAPH_ACTUAL_FILLING_TRUE_SHEAR_SYMBOL_SLOTS_R2
import TOD4_GRAPH_MEAN_CURVATURE_R8

/-! The C30R physical graph symbol, with its original coordinate
density, is the inverse of the same graph metric multiplied by
the true pressure scalar after division by the induced density. -/
namespace EMClassification.Tod4
open Set Function Matrix EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

theorem actualFilling_stationary_symbol_with_same_sheared_density
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel)
    (hG : (G x).det<0) (sym : ((G x)⁻¹).transpose=(G x)⁻¹)
    (hP : 0<stationaryGraphPressure G p x) (i j : Ix3) :
    let P := stationaryGraphPressure G p x
    let H := actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G x) (p x))
    let b := fun i : Ix3=>(∑ j : Ix3,(G x)⁻¹ i.succ j.succ*p x j)-(G x)⁻¹ i.succ 0
    let Q := (G x)⁻¹
    (Real.sqrt (-(G x).det)/Real.sqrt P*(Q i.succ j.succ+b i*b j/P))/Real.sqrt H.det=
      P⁻¹*H⁻¹ i j := by
  intro P H b Q
  let K := actualFillingGraphShearedMetric (G x) (p x)
  have gu : IsUnit (G x).det := isUnit_iff_ne_zero.mpr hG.ne
  have d := (actualFilling_graph_shear_pressure_no_rescale (G x) (p x) gu).1
  change K.det=(G x).det at d
  have loc := actualFilling_actual_graph_shear_inverse_physical_slots (G x) (p x) gu sym
  have z : -(K⁻¹ 0 0)=P := by
    have f := loc.1
    change K⁻¹ 0 0=Q 0 0-2*(∑ j : Ix3,Q 0 j.succ*p x j)+
      (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p x i*p x j) at f
    rw [f]
    change -(Q 0 0-2*(∑ j : Ix3,Q 0 j.succ*p x j)+
      (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p x i*p x j))=
      0-Q 0 0+2*(∑ j : Ix3,Q 0 j.succ*p x j)-
        (∑ i : Ix3,∑ j : Ix3,Q i.succ j.succ*p x i*p x j)
    ring
  have Ks : (K⁻¹).transpose=K⁻¹ := by
    have read := (actualFilling_graph_shear_pressure_no_rescale (G x) (p x) gu).2
    change K⁻¹=_ at read
    rw [read,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]
  have B (a : Ix3) : K⁻¹ a.succ 0= -b a := by
    have ar := loc.2.1 a
    change K⁻¹ a.succ 0=Q a.succ 0-∑ j : Ix3,Q a.succ j.succ*p x j at ar
    rw [ar]
    dsimp only [b]
    ring
  have C (a : Ix3) : K⁻¹ 0 a.succ= -b a := by
    calc
      _ = K⁻¹ a.succ 0 := (congrArg (fun q : R4=>q 0 a.succ) Ks).symm
      _ = _ := B a
  have qR : actualFillingAdaptedSpatialBracket K i j=Q i.succ j.succ+b i*b j/P := by
    unfold actualFillingAdaptedSpatialBracket
    rw [loc.2.2 i j,B i,C j,show K⁻¹ 0 0= -P by linarith only [z]]
    field_simp [hP.ne']
    ring
  have S := actualFilling_symbol_density_divided_by_induced_density K (d.symm ▸ hG)
    (show 0< -(K⁻¹ 0 0) by rw [z]; exact hP) i j
  change (Real.sqrt (-K.det)/Real.sqrt (-(K⁻¹ 0 0))*actualFillingAdaptedSpatialBracket K i j)/
    Real.sqrt H.det= (-(K⁻¹ 0 0))⁻¹*H⁻¹ i j at S
  rwa [d,z,qR] at S

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_stationary_symbol_with_same_sheared_density
