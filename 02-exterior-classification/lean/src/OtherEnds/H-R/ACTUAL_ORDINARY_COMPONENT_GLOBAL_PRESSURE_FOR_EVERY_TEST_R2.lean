import TOD6_OTHER_END_ACTUAL_ORDINARY_ARBITRARY_TEST_INTRINSIC_PRESSURE
import TOD6_OTHER_END_ACTUAL_LABELS_SAME_MARKED_COORDINATES_CONTINUOUS_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- If only this distinguished component has no far corners, choose one pressure
on its own original labels. No information is required about corner labels on
another component of the marked slice. The spatial coordinate is forced by the
embedded end, so precisely this function can be read at every representation. -/
theorem OriginalKIDEndContext.other_end_actual_ordinary_component_global_pressure_for_every_test
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x₀ : Q.raw.outside) (b : ℝ)
    (U : SpaceModel → SpaceModel)
    (hOrd : ∀ x : SpaceModel, b < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point} →
      ¬(l.point ∈ Q.raw.HplusClosed ∧ l.point ∈ Q.raw.HminusClosed)) :
    ∃ R ≥ max b Q.selectedEnd.R₀,
      ∃ P : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → ℝ,
      ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point} →
      ∃ e, OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ
        (fun y => (Q.endMetric y)⁻¹) U (P l) := by
  classical
  obtain ⟨r,hr,hP⟩ := Q.other_end_actual_far_ordinary_pressure_for_arbitrary_test_exists_unique
  let R := max b r
  have hR₀ : Q.selectedEnd.R₀ ≤ R := hr.trans (le_max_right _ _)
  let X := OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)
  let T := {l : X | l.point ∉ Q.raw.outside ∧
    l ∈ closure {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point} ∧
    ∃ x : SpaceModel, R < ‖x‖ ∧ l.point = Q.selectedEnd.ι x}
  obtain ⟨G,_,hRead⟩ := Q.raw.other_end_actual_labels_have_continuous_same_marked_coordinates
    Q.selectedEnd T (by
      intro l hl
      obtain ⟨x,hx,he⟩ := hl.2.2
      exact ⟨x,hR₀.trans_lt hx,he⟩)
  have hEq (l : X) (hl : l ∈ T) (x : SpaceModel) (hx : R < ‖x‖)
      (he : l.point = Q.selectedEnd.ι x) : G l = x :=
    congrArg Subtype.val (Q.selectedEnd.embedded.injective
      (a₁:=⟨G l,(hRead l hl).1⟩) (a₂:=⟨x,hR₀.trans_lt hx⟩)
      ((hRead l hl).2.symm.trans he))
  have ex (l : X) (hl : l ∈ T) : ∃ p : ℝ, ∃ e,
      OtherEndWrittenInwardPressureAt Q.selectedEnd.ι (G l) e l.germ
        (fun y => (Q.endMetric y)⁻¹) U p := by
    obtain ⟨x,hx,he⟩ := hl.2.2
    rw [hEq l hl x hx he]
    have hn := hOrd x ((le_max_left b r).trans_lt hx) l he hl.1 hl.2.1
    have ho : (l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
        (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed) := by
      rcases Q.raw.other_end_actual_original_marked_boundary_has_ordinary_or_corner l hl.1 with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hn h)
    exact (hP x ((le_max_right b r).trans_lt hx) l he ho U).exists
  let P (l : X) : ℝ := if hl : l ∈ T then (ex l hl).choose else 0
  refine ⟨R,max_le (le_max_left _ _) hR₀,P,?_⟩
  intro x hx l he ho hCl
  have hl : l ∈ T := ⟨ho,hCl,x,hx,he⟩
  rw [←hEq l hl x hx he]
  simpa only [P,dite_eq_left hl] using (ex l hl).choose_spec

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_ordinary_component_global_pressure_for_every_test
