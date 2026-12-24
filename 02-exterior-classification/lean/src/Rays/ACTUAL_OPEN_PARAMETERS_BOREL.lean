import RAY_ACTUAL_CUT_BOREL_R3
import RAY_ACTUAL_CUT_PARTITION_R2
import RAY_ACTUAL_OPEN_PARAMETERS
import NULL_AREA_CUT_GRAPH_MEASURE

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput
noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

theorem openRayParameters_measurable (hs : H.GoodSphere R) :
    MeasurableSet (H.openRayParameters x₀ hR time) := by
  have hcut := physicalRayCut_measurable (H:=H) (x₀:=x₀) (hR:=hR) (time:=time) hs
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hcut.comp measurable_snd))

/-- All admitted parameters omitted by the open interval model are
carried by the measurable, product-null graph of finite cut times. -/
theorem admittedRay_cut_exception_null (μ : Measure ActualEndUnitSphere) [SFinite μ]
    (hs : H.GoodSphere R) :
    (μ.prod volume) {b : ActualEndUnitSphere × ℝ |
      H.admittedRay x₀ hR time b.1 b.2 ∧
      (b.2,b.1) ∉ H.openRayParameters x₀ hR time} = 0 := by
  let c := fun a => (H.physicalRayCut x₀ hR time a).toReal
  have hc : Measurable c := ENNReal.measurable_toReal.comp (physicalRayCut_measurable hs)
  apply measure_mono_null _ (rayCut_graph_measure_zero μ c hc)
  intro b hb
  rcases admittedRay_open_or_cut hs hb.1 with hopen | hend
  · exact False.elim (hb.2 ⟨admittedRay_pos hb.1,hopen⟩)
  · exact hend.2

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.openRayParameters_measurable
#print axioms EMClassification.ClassificationInput.admittedRay_cut_exception_null
