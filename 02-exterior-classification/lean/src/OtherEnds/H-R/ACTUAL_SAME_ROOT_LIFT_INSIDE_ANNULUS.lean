import TOD6_OTHER_END_ACTUAL_SAME_BOUNDARY_CARRIER_CLOSED_MARKED_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- Only below the two strict radial cutoffs does the original inverse
section stay entirely in the closed annular carrier. This is a
continuity consequence for the same written root coordinates. -/
theorem other_end_actual_same_root_lift_is_in_annulus_when_center_is_interior
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (a b δ : ℝ) (hδ : 0 < δ)
    (F : LabelPlane → SpaceModel) (hF : ContinuousAt F 0)
    (hA : a < ‖F 0‖) (hB : ‖F 0‖ < b) (L : LabelPlane → X)
    (hRead : ∀ y ∈ ball 0 δ, (L y).point = E.ι (F y) ∧
      L y ∈ closure {l : X | ∃ p ∈ H.cutComponent x₀, l.point = p.val} ∧
      (L y).point ∉ H.outside) :
    ∃ r > 0, r ≤ δ ∧ MapsTo L (ball 0 r) (H.otherEndActualBoundaryCarrier E x₀ a b) := by
  have hR : ∀ᶠ y in 𝓝 (0:LabelPlane), a < ‖F y‖ ∧ ‖F y‖ < b :=
    hF.norm (Ioo_mem_nhds hA hB)
  have hB' : ∀ᶠ y in 𝓝 (0:LabelPlane), y ∈ ball 0 δ := ball_mem_nhds 0 hδ
  obtain ⟨r,hr,hR'⟩ := Metric.mem_nhds_iff.mp (hB'.and hR)
  let τ := min r δ
  refine ⟨τ,lt_min hr hδ,min_le_right _ _,?_⟩
  intro y hy
  obtain ⟨hY,hL,hU⟩ := hR' (ball_subset_ball (min_le_left _ _) hy)
  obtain ⟨he,hc,ho⟩ := hRead y hY
  exact ⟨⟨⟨F y,⟨hL.le,hU.le⟩,he.symm⟩,hc⟩,ho⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_same_root_lift_is_in_annulus_when_center_is_interior
