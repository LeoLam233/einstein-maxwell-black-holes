import NULL_AREA_MEASURE_GLUE_R2
import NULL_AREA_REGULAR_BRANCH_R2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Borel representative of the written inverse on the chart target.
The value outside the chart does not affect the pushed chart measure. -/
def nullAreaChartExtension (e : OpenPartialHomeomorph X E) (p : X) : E → X := by
  classical
  exact e.target.piecewise e.symm (fun _ => p)

theorem nullAreaChartExtension_measurable (e : OpenPartialHomeomorph X E) (p : X) :
    Measurable (nullAreaChartExtension e p) := by
  classical
  exact e.continuousOn_symm.measurable_piecewise continuous_const.continuousOn
    e.open_target.measurableSet

def nullAreaWrittenChartMeasure (e : OpenPartialHomeomorph X E) (p : X)
    (volumeE : Measure E) (ρ : E → ℝ) : Measure X :=
  Measure.map (nullAreaChartExtension e p)
    ((volumeE.withDensity (fun z => ENNReal.ofReal (ρ z))).restrict e.target)

theorem nullAreaWrittenChartMeasure_apply (e : OpenPartialHomeomorph X E) (p : X)
    (volumeE : Measure E) (ρ : E → ℝ) {A : Set X} (hA : MeasurableSet A) :
    nullAreaWrittenChartMeasure e p volumeE ρ A =
      (volumeE.withDensity (fun z => ENNReal.ofReal (ρ z))) (e '' (A ∩ e.source)) := by
  classical
  rw [nullAreaWrittenChartMeasure,Measure.map_apply (nullAreaChartExtension_measurable e p) hA,
    Measure.restrict_apply (hA.preimage (nullAreaChartExtension_measurable e p))]
  congr 1
  ext y
  constructor
  · intro hy
    have hz := hy.2
    refine ⟨e.symm y,⟨?_,e.map_target hz⟩,e.right_inv hz⟩
    have hyA := hy.1
    change nullAreaChartExtension e p y ∈ A at hyA
    simpa [nullAreaChartExtension,hz] using hyA
  · rintro ⟨x,⟨hx,hxs⟩,rfl⟩
    refine ⟨?_,e.map_source hxs⟩
    change nullAreaChartExtension e p (e x) ∈ A
    simpa [nullAreaChartExtension,e.map_source hxs,e.left_inv hxs] using hx

end
end EMClassification
#print axioms EMClassification.nullAreaChartExtension_measurable
#print axioms EMClassification.nullAreaWrittenChartMeasure_apply
