import C30RTod5TheMeasuredInteriorAngleOfTheSameActualFiniteGraphSuppliesItsBoundedJetAndStrictPressureInTheTrueRegularSignedRoom
import integration_tod3.RestActualMetricProducedFoliationNormal

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- Smoothness of the exact normalized conormal of the same tilted graph.
This asks for positive pressure only along the graph, and requires no
stationarity of the actual ambient matrix in the receiving coordinates. -/
theorem c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth
    (G:Cov2)(h:V→ℝ)(U:Set V)(W:Set E)(Uo:IsOpen U)
    (hs:ContDiffOn ℝ ∞ h U)
    (Gs:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)
    (gd:∀z∈W,(G z).det≠0):
    let j:=actualGraphTiltedRepackImmersion h
    let p:=actualGraphVerticalPhysicalSlope h
    MapsTo j U W→(∀x∈U,0<stationaryGraphPressure G p (j x))→
    ContDiffOn ℝ ∞ (fun x=>stationaryGraphNormalCoord G p (j x)) U:=by
  intro j p toW pos
  have jc:ContDiffOn ℝ ∞ j U:=actualAxisRepack.symm.contDiff.comp_contDiffOn
    (hs.prodMk contDiffOn_id)
  have ds:ContDiffOn ℝ ∞ (fderiv ℝ h) U:=hs.fderiv_of_isOpen Uo (m:=∞) (by simp)
  have slope (i:Ix3): EqOn (fun x=>p (j x) i) (fun x=>fderiv ℝ h x (endUnitAxis i)) U:=by
    intro x X
    change (actualGraphFullJetDisplay h (actualAxisRepack (actualAxisRepack.symm (h x,x))).2).2.2.ofLp i=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis h x i
  have sc(i:Ix3):ContDiffOn ℝ ∞ (fun x=>p (j x) i) U:=
    (ds.clm_apply contDiffOn_const).congr (slope i)
  have inverse(i k:Ix4):ContDiffOn ℝ ∞ (fun x=>((G (j x))⁻¹) i k) U:=
    (actualMatrix_inverse_coefficient_contDiffOn W G Gs gd i k).comp jc toW
  have Q(a:Ix4):ContDiffOn ℝ ∞ (fun x=>∑ i:Ix3,((G (j x))⁻¹) a i.succ*p (j x) i) U:=
    ContDiffOn.sum (fun i _=>(inverse a i.succ).mul (sc i))
  have R:ContDiffOn ℝ ∞
      (fun x=>∑ i:Ix3,∑ k:Ix3,((G (j x))⁻¹) i.succ k.succ*p (j x) i*p (j x) k) U:=
    ContDiffOn.sum (fun i _=>ContDiffOn.sum (fun k _=>((inverse i.succ k.succ).mul (sc i)).mul (sc k)))
  have P:ContDiffOn ℝ ∞ (fun x=>stationaryGraphPressure G p (j x)) U:=
    ((contDiffOn_const.sub (inverse 0 0)).add (contDiffOn_const.mul (Q 0))).sub R
  have D:ContDiffOn ℝ ∞ (fun x=>Real.sqrt (stationaryGraphPressure G p (j x))) U:=
    P.sqrt (fun x X=>(pos x X).ne')
  have nS(i:Ix4):ContDiffOn ℝ ∞ (fun x=>stationaryGraphNormalCoord G p (j x) i) U:=
    ((Q i).sub (inverse i 0)).div D (fun x X=>(Real.sqrt_pos.2 (pos x X)).ne')
  apply ContDiffOn.congr (ContDiffOn.sum (fun i (_:i∈(Finset.univ:Finset Ix4))=>
    (nS i).smul (contDiffOn_const (c:=eAxis i))))
  intro x _
  exact (sum_smul_eAxis (stationaryGraphNormalCoord G p (j x))).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth
