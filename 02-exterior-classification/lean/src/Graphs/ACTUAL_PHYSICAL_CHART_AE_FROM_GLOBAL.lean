import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_ROUGH_LP_R6

/-! Pull back an almost-everywhere identity through the actual
physical compact chart, without evaluating any rough representative
on a discarded physical null set. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualFilling_physical_compact_chart_preserves_ae_eq
    (A : ActualSpatialMetricAtlas B) (p : B) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart p).source)
    {Y : Type*} (u v : B→Y) (h : u=ᵐ[A.volume] v) :
    (u∘(A.chart p).symm)=ᵐ[(volume : Measure SpaceModel).restrict (A.chart p '' K)]
      (v∘(A.chart p).symm) := by
  let e := A.chart p
  let q := actualFillingPhysicalChartInverse e p
  let ν := (volume : Measure SpaceModel).restrict (e '' K)
  obtain ⟨_,_,P⟩ := actualFilling_physical_compact_chart_push_volume A p K Kc Kn Ks
  have qM := actualFilling_physical_chart_inverse_measurable e p
  have H : MeasurePreserving q ν (ν.map q) := ⟨qM,rfl⟩
  have ac : ν.map q ≪ A.volume := Measure.absolutelyContinuous_of_le_smul P
  have hMap : u=ᵐ[ν.map q] v := h.filter_mono ac.ae_le
  have j := H.quasiMeasurePreserving.ae_eq_comp hMap
  classical
  filter_upwards [j,ae_restrict_mem (nullArea_regular_image_borel e Kc.isClosed.measurableSet Ks)]
    with y heq hy
  obtain ⟨x,hx,rfl⟩ := hy
  have yR : q (e x)=e.symm (e x) := by
    change (e.target.piecewise e.symm (fun _=>p)) (e x)=_
    exact piecewise_eq_of_mem _ _ _ (e.map_source (Ks hx))
  change u (q (e x))=v (q (e x)) at heq
  simpa only [Function.comp_apply,yR] using heq

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_compact_chart_preserves_ae_eq