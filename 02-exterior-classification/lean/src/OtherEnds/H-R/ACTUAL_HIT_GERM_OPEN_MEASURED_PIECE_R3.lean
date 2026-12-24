import TOD6_OTHER_END_ACTUAL_WRITTEN_PIECE_CHARGES_SPHERE_MEASURE_R3
import TOD6_OTHER_END_ACTUAL_C2_OPEN_WINDOWS
open Set Filter Function MeasureTheory
open scoped Topology Manifold ENNReal
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Restrict the local differentiable physical hit reading to one true
sphere chart. Only admitted labels pay a pointwise Jacobian bound. -/
theorem other_end_actual_local_hit_germ_yields_open_measured_piece
    (D : Set ActualEndUnitSphere) (F : ActualEndUnitSphere → LabelPlane)
    (a : ActualEndUnitSphere) (X : LabelPlane → LabelPlane) (ρ : LabelPlane → ℝ)
    (h : ∀ᶠ b in 𝓝 a, b ∈ D →
      F b = X (extChartAt LabelPlaneModel a b) ∧
      DifferentiableAt ℝ X (extChartAt LabelPlaneModel a b) ∧
      |(fderiv ℝ X (extChartAt LabelPlaneModel a b)).det| ≤ 2*ρ (extChartAt LabelPlaneModel a b)) :
    ∃ U : Set ActualEndUnitSphere, IsOpen U ∧ a ∈ U ∧
      U ⊆ (extChartAt LabelPlaneModel a).source ∧
      (∀ b ∈ D ∩ U, F b = X (extChartAt LabelPlaneModel a b)) ∧
      (∀ z ∈ (extChartAt LabelPlaneModel a) '' (D ∩ U),
        HasFDerivAt X (fderiv ℝ X z) z ∧ |(fderiv ℝ X z).det| ≤ 2*ρ z) := by
  let e := extChartAt LabelPlaneModel a
  have hNear : ∀ᶠ b in 𝓝 a, b ∈ e.source :=
    (isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a)
  obtain ⟨U,hU,hO,ha⟩ := mem_nhds_iff.mp (hNear.and h)
  refine ⟨U,hO,ha,fun b hb => (hU hb).1,fun b hb => ((hU hb.2).2 hb.1).1,?_⟩
  rintro z ⟨b,hb,rfl⟩
  have hRead := (hU hb.2).2 hb.1
  exact ⟨hRead.2.1.hasFDerivAt,hRead.2.2⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_local_hit_germ_yields_open_measured_piece


