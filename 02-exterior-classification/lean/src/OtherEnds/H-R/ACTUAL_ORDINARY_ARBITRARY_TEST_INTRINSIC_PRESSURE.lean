import TOD6_OTHER_END_ACTUAL_FAR_BOUNDARY_INTRINSIC_PRESSURE_EXISTS_UNIQUE_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- At true ordinary labels every actual constant coordinate test is
allowed. In particular the ordinary-only branch can use all three
independent axes; this is not assumed on a genuine two-sheet corner. -/
theorem OriginalKIDEndContext.other_end_actual_far_ordinary_pressure_for_arbitrary_test_exists_unique
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x →
      ((l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
       (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed)) →
      ∀ U : SpaceModel → SpaceModel, ∃! P : ℝ, ∃ e : SpaceModel,
        OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ
          (fun y => (Q.endMetric y)⁻¹) U P := by
  obtain ⟨R,hR,hOrd⟩ := Q.other_end_actual_ordinary_produces_intrinsic_pressure
  refine ⟨R,hR,?_⟩
  intro x hx l hE ho U
  obtain ⟨e,P,hP⟩ := hOrd x hx l hE ho U
  have hj : ContinuousAt Q.selectedEnd.ι x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (hR.trans_lt hx))).continuousAt
  exact ⟨P,⟨e,hP⟩,fun t ⟨d,hQ⟩ =>
    other_end_actual_written_inward_pressure_independent_of_local_direction
      Q.selectedEnd.ι x d e l.germ (fun y => (Q.endMetric y)⁻¹) U hj t P hQ hP⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_far_ordinary_pressure_for_arbitrary_test_exists_unique
