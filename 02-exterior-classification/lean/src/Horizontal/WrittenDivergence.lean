import C30RSeatHorizontalNormalJets

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

def c30rEntryMap (i j : Ix4) : C30RGraphDatum→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj j : (Ix4→ℝ)→L[ℝ]ℝ).comp
    ((ContinuousLinearMap.proj i : (Ix4→Ix4→ℝ)→L[ℝ](Ix4→ℝ)).comp (ContinuousLinearMap.fst ℝ (Matrix Ix4 Ix4 ℝ) (Ix3→ℝ)))

theorem c30rMetricCoefficientActualPartial (G : Cov2) (p : GraphSlopeField) (z:SpaceTimeModel)
    (dif : DifferentiableAt ℝ (c30rMetricSlope G p) z) (i j a:Ix4) :
    chartPartial (fun t=>G t i j) z a=(fderiv ℝ (c30rMetricSlope G p) z (eAxis a)).1 i j := by
  have h := (c30rEntryMap i j).hasFDerivAt.comp z dif.hasFDerivAt
  change HasFDerivAt (fun t=>G t i j) _ z at h
  rw [chartPartial,h.fderiv];rfl

def c30rWrittenConnection (v:C30RGraphDatum) (J:Ix4→C30RGraphDatum) (a i j:Ix4) : ℝ :=
  (∑ b:Ix4,v.1⁻¹ a b*((J i).1 b j+(J j).1 b i-(J b).1 i j))/2

def c30rGraphDivergenceData (v:C30RGraphDatum) (J:Ix4→C30RGraphDatum) : ℝ :=
  ∑ i:Ix4,(fderiv ℝ (c30rNormalFromDatum i) v (J i)+
      ∑ j:Ix4,c30rWrittenConnection v J i i j*c30rNormalFromDatum j v)

theorem c30rWrittenConnectionIsPhysical (G : Cov2) (p : GraphSlopeField) (z:SpaceTimeModel)
    (d:DifferentiableAt ℝ (c30rMetricSlope G p) z) (a i j:Ix4) :
    christoffel G z a i j=c30rWrittenConnection (c30rMetricSlope G p z) (fun k=>fderiv ℝ (c30rMetricSlope G p) z (eAxis k)) a i j := by
  unfold christoffel c30rWrittenConnection
  simp only [c30rMetricCoefficientActualPartial G p z d]
  rfl

theorem c30rWrittenDivergenceIsTrue (G:Cov2) (p:GraphSlopeField) (x:SpaceTimeModel)
    (hp:0<stationaryGraphPressure G p x) (d:DifferentiableAt ℝ (c30rMetricSlope G p) x) :
    chartVectorDivergence G (stationaryGraphNormalCoord G p) x=
      c30rGraphDivergenceData (c30rMetricSlope G p x) (fun a=>fderiv ℝ (c30rMetricSlope G p) x (eAxis a)) := by
  unfold chartVectorDivergence c30rGraphDivergenceData
  apply Finset.sum_congr rfl
  intro i hi
  rw [c30rNormalReadsActualJet G p x hp d i i]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [c30rWrittenConnectionIsPhysical G p x d]
  rfl

#print axioms c30rMetricCoefficientActualPartial
#print axioms c30rWrittenDivergenceIsTrue
end
end EMClassification.Tod4
