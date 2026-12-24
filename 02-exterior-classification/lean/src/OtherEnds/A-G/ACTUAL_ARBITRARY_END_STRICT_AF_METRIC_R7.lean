import TOD6_OTHER_END_ACTUAL_ARBITRARY_END_METRIC_ALL_SLOTS_R6
import TOD2_NORM_AF_MATRIX_R5
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_uniform_written_metric_comparison
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ max E.R₀ 1, ∀ x : SpaceModel, R < ‖x‖ → ∀ m : M,
      E.ι x ∈ (extChartAt STModel m).source → ∀ v : SpaceModel,
      ‖v‖^2/2 ≤ immersionMetric (coordTensor H.g m) ((extChartAt STModel m) ∘ E.ι) x v v := by
  obtain ⟨R,hR,h⟩ := original_af_uniform_far_spacelike_matrix E.af
  refine ⟨R,hR,fun x hx m hm v => ?_⟩
  rw [H.other_end_induced_metric_all_actual_slots E m x
    ((le_max_left E.R₀ 1).trans_lt (hR.trans_lt hx)) hm]
  rw [EuclideanSpace.real_norm_sq_eq]
  have hV := (h x hx).2 (fun i => v i)
  change _ ≤ ∑ i, ∑ j, (endH H.g E.ι x) i j * v i * v j
  linarith only [hV]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_uniform_written_metric_comparison