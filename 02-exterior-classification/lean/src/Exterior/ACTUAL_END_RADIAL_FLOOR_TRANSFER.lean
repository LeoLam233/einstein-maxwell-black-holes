import DOC_ACTUAL_END_METRIC_READ_R3
import DOC_ACTUAL_AF_QUADRATIC_FLOOR_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualSelectedEnd_metricFloor
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ R' ≥ H.R, ∀ x : SpaceModel, R' < ‖x‖ → ∀ v : SpaceModel,
      (1/2 : ℝ) * ‖v‖^2 ≤ H.g (H.selectedEnd.ι x)
        (mfderiv CutModel STModel H.selectedEnd.ι x v)
        (mfderiv CutModel STModel H.selectedEnd.ι x v) := by
  obtain ⟨Q,_,paid⟩ := actualAF_quadratic_floor H.selectedEnd.af
  refine ⟨max H.R Q,le_max_left _ _,?_⟩
  intro x hx v
  have h₀ := H.beyond_original_radius.trans ((le_max_left H.R Q).trans_lt hx)
  have openTail : IsOpen {y : SpaceModel | H.selectedEnd.R₀ < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have smooth : ContMDiffAt CutModel STModel ∞ H.selectedEnd.ι x :=
    H.selectedEnd.smooth.contMDiffAt (openTail.mem_nhds h₀)
  exact (paid x ((le_max_right H.R Q).trans_lt hx) v).trans_eq
    (endH_quadratic_is_actual H.g H.selectedEnd.ι x smooth v)

end EMClassification

#print axioms EMClassification.ClassificationInput.actualSelectedEnd_metricFloor
