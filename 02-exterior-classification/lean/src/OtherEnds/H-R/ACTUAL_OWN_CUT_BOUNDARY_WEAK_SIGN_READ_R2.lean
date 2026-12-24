import TOD6_OTHER_END_ACTUAL_LOCALIZED_CUT_CLOSURE_MARKED_READER_R2
import TOD6_OTHER_END_ACTUAL_CLOSED_CUT_LABEL_WEAK_CUT_SIGNS_R2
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

/-- On an actual original marked cut, every boundary label of the
chosen side satisfies the weak signs of the same written functions
whenever these describe the local strict side near that point. -/
theorem other_end_actual_own_cut_component_boundary_reads_two_written_weak_signs
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (l : X) (x : SpaceModel) (hx : E.R₀ < ‖x‖)
    (hX : l.point = E.ι x) (hOut : l.point ∉ H.outside)
    (hCl : l ∈ closure {q : X | ∃ p ∈ H.cutComponent x₀, p.val = q.point})
    (W A : Set M) (hW : IsOpen W) (hA : IsOpen A) (hSub : A ⊆ H.outside)
    (hl : l ∈ OriginalExteriorSideGerm.sideWindow W A) (f g : SpaceModel → ℝ)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hSign : ∀ᶠ y in 𝓝 x, E.ι y ∈ A ↔ 0 < f y ∧ 0 < g y) :
    0 ≤ f x ∧ 0 ≤ g x ∧ (f x = 0 ∨ g x = 0) := by
  let r := (‖x‖-E.R₀)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hR : E.R₀ < ‖x‖-r := by dsimp [r]; linarith
  obtain ⟨U,_,hU,G,hG,hRead,hLocal⟩ := H.other_end_actual_localized_cut_closure_has_same_open_marked_reader
    E x₀ x r hr hR
  let C := {q : X | ∃ p ∈ H.cutComponent x₀, p.val = q.point} ∩
    OriginalExteriorSideGerm.point ⁻¹' U
  have hlC : l ∈ closure C := hLocal l hCl (hX.symm ▸ hU)
  have hGx : G l = x := by
    apply congrArg Subtype.val (E.embedded.injective (a₁:=⟨G l,(hRead l hlC).1⟩)
      (a₂:=⟨x,hx⟩) ?_)
    exact (hRead l hlC).2.trans hX
  have hCE : ∀ q ∈ C, q.point ∈ H.outside := by
    rintro q ⟨⟨p,_,hP⟩,_⟩
    exact hP ▸ p.property
  have hEg : ∀ᶠ q in 𝓝[C] l, E.ι (G q) = q.point :=
    (show ∀ᶠ q in 𝓝[C] l, q ∈ C from self_mem_nhdsWithin).mono
      (fun q hq => (hRead q (subset_closure hq)).2)
  have h := other_end_actual_closed_cut_label_reads_weak_cut_signs
    H.outside W A C hCE hSub hW hA l hlC hl hOut E.ι G (hG l hlC)
    hEg (hRead l hlC).2 f g (hGx.symm ▸ hf) (hGx.symm ▸ hg) (hGx.symm ▸ hSign)
  rwa [hGx] at h

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_own_cut_component_boundary_reads_two_written_weak_signs
