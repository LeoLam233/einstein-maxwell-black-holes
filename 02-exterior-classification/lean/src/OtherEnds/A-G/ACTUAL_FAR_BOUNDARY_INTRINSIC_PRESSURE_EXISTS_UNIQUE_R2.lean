import TOD6_OTHER_END_ACTUAL_NATIVE_CORNER_INTRINSIC_PRESSURE_AT_LABEL_R4
import TOD6_OTHER_END_ACTUAL_NATIVE_ORDINARY_INTRINSIC_PRESSURE_AT_LABEL_R4
import TOD6_OTHER_END_ACTUAL_PRESSURE_INDEPENDENT_INWARD_DIRECTION_R4
import TOD6_OTHER_END_ACTUAL_TRUE_BOUNDARY_ORDINARY_OR_CORNER_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- Both native Killing rows give well-defined pressure values on
every sufficiently far actual separated boundary label. Local root
rooms may choose different inward directions, without changing
the value on the original label. -/
theorem OriginalKIDEndContext.other_end_actual_far_boundary_intrinsic_pressure_exists_unique
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hS : s=1 ∨ s= -1) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
        l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside → ∀ dual : Bool,
        ∃! P : ℝ, ∃ e : SpaceModel,
          OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ
            (fun y => (Q.endMetric y)⁻¹) (Q.otherEndNativeRealRaisedField s dual) P := by
  obtain ⟨R,hR,hOrd⟩ := Q.other_end_actual_ordinary_produces_intrinsic_pressure
  obtain ⟨R',hCor⟩ := Q.other_end_actual_corner_produces_intrinsic_pressure s hS
  refine ⟨max R R',hR.trans (le_max_left _ _),?_⟩
  intro x hx l hE ho dual
  have hO : R < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hC : R' < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hTail : Q.selectedEnd.R₀ < ‖x‖ := hR.trans_lt hO
  have hj : ContinuousAt Q.selectedEnd.ι x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hTail)).continuousAt
  let I : SpaceModel → Matrix Ix3 Ix3 ℝ := fun y => (Q.endMetric y)⁻¹
  let U := Q.otherEndNativeRealRaisedField s dual
  have hEx : ∃ e P, OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ I U P := by
    rcases Q.raw.other_end_actual_original_marked_boundary_has_ordinary_or_corner l ho with h|h|h
    · exact hOrd x hO l hE (Or.inl h) U
    · exact hOrd x hO l hE (Or.inr h) U
    · exact hCor x hC l hE h.1 h.2 dual
  obtain ⟨e,P,hP⟩ := hEx
  exact ⟨P,⟨e,hP⟩,fun Q' ⟨d,hQ'⟩ =>
    other_end_actual_written_inward_pressure_independent_of_local_direction
      Q.selectedEnd.ι x d e l.germ I U hj Q' P hQ' hP⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_far_boundary_intrinsic_pressure_exists_unique
