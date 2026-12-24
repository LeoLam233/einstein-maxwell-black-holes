import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FIXED_VOLUME_SYMBOL_EXACT

/-! The actual gradient slot of the nonstationary tilted flux
is the same weighted inverse of the induced physical metric.
No coefficient is frozen in the height or time direction
when taking other derivatives of the full graph equation. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_tilted_frozen_flux_gradient_symbol
    (G : Cov2) (x : SpaceModel) (u : ℝ) (p : SpaceModel) (i j : Ix3)
    (F : DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i.succ) (x,u,p))
    (neg : (G (actualAxisRepack.symm (u,x))).det<0)
    (sym : ((G (actualAxisRepack.symm (u,x)))⁻¹).transpose=(G (actualAxisRepack.symm (u,x)))⁻¹)
    (p₀ : 0<stationaryGraphPressure G (fun _ k=>p k) (actualAxisRepack.symm (u,x)))
    (h₀ : 0<(actualFillingAdaptedSpatialMetric
      (actualFillingGraphShearedMetric (G (actualAxisRepack.symm (u,x))) p)).det) :
    let z := actualAxisRepack.symm (u,x)
    let h := actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) p)
    let P := stationaryGraphPressure G (fun _ k=>p k) z
    fderiv ℝ (actualGraphVerticalFrozenJetFlux G i.succ) (x,u,p) (0,0,endUnitAxis j)=
      (Real.sqrt h.det*P⁻¹)*(h⁻¹) i j := by
  intro z h P
  let e := endUnitAxis j
  let R := fun t : ℝ=>(x,u,p+t • e)
  have hV : HasDerivAt (fun t : ℝ=>p+t • e) e 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add p)
  have hR : HasDerivAt R ((0,0,e):ActualGraphFullJet) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk ((hasDerivAt_const (0:ℝ) u).prodMk hV)
  have atR : R 0=(x,u,p) := by simp [R]
  have DS := ((atR.symm ▸ F : DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i.succ) (R 0)).hasFDerivAt).comp_hasDerivAt 0 hR
  rw [atR] at DS
  have T := actualFilling_true_normalized_current_directional_derivative G z p e i
    (1:Matrix Ix3 Ix3 ℝ) (by simp) neg sym p₀ h₀
  change HasDerivAt _ (∑ k : Ix3,Real.sqrt h.det/Real.sqrt (1:Matrix Ix3 Ix3 ℝ).det*
    P⁻¹*(h⁻¹) i k*e k) 0 at T
  have cf : (Real.sqrt (1:Matrix Ix3 Ix3 ℝ).det)=1 := by simp
  rw [cf,div_one,Finset.sum_eq_single j] at T
  · have S : (actualGraphVerticalFrozenJetFlux G i.succ)∘R =
        (fun t=>actualFillingFixedDensityGraphCurrent G (actualFillingGraphDirectionalSlope p e t)
          z (1:Matrix Ix3 Ix3 ℝ) i) := by
      funext t
      have Q : (fun (_ : SpaceTimeModel) k=>(p+t • e) k)=
          actualFillingGraphDirectionalSlope p e t := by
        funext q k
        rfl
      change chartVolumeDensity G z *
        stationaryGraphNormalCoord G (fun _ k=>(p+t • e) k) z i.succ=_
      rw [Q]
      simp [actualFillingFixedDensityGraphCurrent,stationaryGraphSpatialFlux]
    rw [←S,show e j=1 by simp [e,endUnitAxis],mul_one] at T
    exact DS.unique T
  · intro k _ K
    simp [e,endUnitAxis,Ne.symm K]
  · simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tilted_frozen_flux_gradient_symbol
