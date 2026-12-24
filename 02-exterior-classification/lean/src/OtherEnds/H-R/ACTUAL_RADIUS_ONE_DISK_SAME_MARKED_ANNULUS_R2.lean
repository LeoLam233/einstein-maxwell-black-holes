import TOD6_OTHER_END_ACTUAL_FIXED_DISK_ROOMS_ACROSS_RADIAL_CUTOFF
import TOD6_OTHER_END_ACTUAL_SAME_BOUNDARY_CARRIER_CLOSED_MARKED_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- On the actual component, the radius-one projected disk is lifted in
a bounded marked annulus centered at the actual label. The marked
coordinate is unique and paid by the original embedding. -/
theorem other_end_actual_radius_one_disk_from_same_closed_marked_annulus
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (x : SpaceModel) (q : X) (hX : q.point = E.ι x)
    (hQ : q ∈ closure {l : X | ∃ p ∈ H.cutComponent x₀, l.point = p.val})
    (hOut : q.point ∉ H.outside) (π : SpaceModel →L[ℝ] LabelPlane)
    (f : X → ℝ) (a L c : ℝ) (ha : 0 < a) (hL : 0 ≤ L) (hq : 2*a ≤ f q)
    (hFar : E.R₀ < ‖x‖-L-1) :
    let lo := ‖x‖-L-1
    let hi := ‖x‖+L+1
    let K := H.otherEndActualBoundaryCarrier E x₀ lo hi
    let T := {l : X | ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ l.point = E.ι y}
    let Z := π '' {u | c < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = E.ι u}
    ContinuousOn f K →
    (∀ G : X → SpaceModel, ContinuousOn G T →
      (∀ l ∈ T, E.R₀ < ‖G l‖ ∧ l.point = E.ι (G l)) →
      (∀ l ∈ K, a < f l → π (G l) ∈ Z) ∧
      ∀ l ∈ K, a < f l →
        ∃ U ∈ 𝓝 l, ∃ V : Set LabelPlane, IsOpen V ∧ π (G l) ∈ V ∧
        ∃ A : LabelPlane → X, ContinuousOn A V ∧
        (∀ y ∈ V, π (G (A y)) = y) ∧
        (∀ k ∈ U ∩ K, π (G k) ∈ V → A (π (G k)) = k) ∧
        (∀ y z, y ∈ V → z ∈ V →
          dist (G (A y)) (G (A z)) ≤ L * dist y z ∧
          dist (f (A y)) (f (A z)) ≤ (a/2) * dist y z) ∧
        (lo < ‖G l‖ → ‖G l‖ < hi →
          ∃ V₀ : Set LabelPlane, IsOpen V₀ ∧ π (G l) ∈ V₀ ∧ V₀ ⊆ V ∧ MapsTo A V₀ K)) →
    ball (π x) 1 ⊆ Z := by
  intro lo hi K T Z hf hLocal
  have hLo : lo ≤ ‖x‖ := by dsimp [lo]; linarith
  have hHi : ‖x‖ ≤ hi := by dsimp [hi]; linarith
  have hKq : q ∈ K := ⟨⟨⟨x,⟨hLo,hHi⟩,hX.symm⟩,hQ⟩,hOut⟩
  obtain ⟨hK,G₁,_,hRead₁⟩ := H.other_end_actual_same_component_boundary_carrier_closed_marked
    E x₀ lo hi hFar H.actualOutside_isOpen
  have hKT : K ⊆ T := by
    intro l hl
    obtain ⟨hℓ,_,he⟩ := hRead₁ l hl
    exact ⟨G₁ l,hFar.trans_le hℓ,he⟩
  obtain ⟨G,hG,hRead⟩ := H.other_end_actual_labels_have_continuous_same_marked_coordinates
    E T (fun _ hl => hl)
  have hMark : G q = x := by
    apply congrArg Subtype.val (E.embedded.injective
      (a₁:=⟨G q,(hRead q (hKT hKq)).1⟩) (a₂:=⟨x,hFar.trans_le hLo⟩) ?_)
    exact (hRead q (hKT hKq)).2.symm.trans hX
  obtain ⟨hCover,hRooms⟩ := hLocal G hG hRead
  have hResult := H.other_end_actual_fixed_disk_from_inverse_rooms_across_radial_cutoff
    E K hK G (hG.mono hKT) (fun l hl => (hRead l (hKT hl)).2) π f hf a (a/2) L 1 (by positivity)
    hL zero_lt_one q hKq (by rw [hMark,mul_one]; linarith)
    (by rw [mul_one]; linarith) Z lo hi
    (by rw [hMark,mul_one]; dsimp [lo]; linarith)
    (by rw [hMark,mul_one]; dsimp [hi]; linarith) hCover hRooms
  rwa [hMark] at hResult

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_radius_one_disk_from_same_closed_marked_annulus
