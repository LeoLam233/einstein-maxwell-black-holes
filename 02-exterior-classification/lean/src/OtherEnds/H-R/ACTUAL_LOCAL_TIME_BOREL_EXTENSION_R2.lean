import TOD6_OTHER_END_ACTUAL_HIT_SPHERE_LABEL_SET_BOREL
import NULL_AREA_ACTUAL_SPHERE_MEASURE
open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A locally written original hit time contributes to the Borel label
cover without any arbitrary choices of times on the overlap. -/
theorem other_end_locally_written_hit_time_has_measurable_extension
    (a : ActualEndUnitSphere) (V : Set LabelPlane) (hV : IsOpen V)
    (τ : LabelPlane → ℝ) (hτ : ContinuousOn τ V) :
    ∃ σ : ActualEndUnitSphere → ℝ, Measurable σ ∧
      ∀ b ∈ (extChartAt LabelPlaneModel a).source,
        extChartAt LabelPlaneModel a b ∈ V → σ b = τ (extChartAt LabelPlaneModel a b) := by
  classical
  let e : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane := nullAreaRealExtOpenChart a
  let U := e.source ∩ e ⁻¹' V
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source hV
  have hUE : ContinuousOn (τ ∘ e) U := by
    exact hτ.comp (e.continuousOn.mono inter_subset_left) (fun _ hb => hb.2)
  let σ := U.piecewise (τ ∘ e) (fun _ => (0:ℝ))
  refine ⟨σ,hUE.measurable_piecewise continuous_const.continuousOn hU.measurableSet,?_⟩
  intro b hb hB
  exact piecewise_eq_of_mem U (τ ∘ e) _ ⟨hb,hB⟩

end
end EMClassification
#print axioms EMClassification.other_end_locally_written_hit_time_has_measurable_extension

