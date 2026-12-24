import NULL_AREA_OUTER_TUBE_MARGIN_TRANSFER
import NULL_AREA_ACTUAL_GENERATOR_CONT_R4
import GEODESIC_ACTUAL_AF_SPHERE_COEFFICIENT_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Beyond a single sufficiently large radius, the original sphere is
strictly admissible and the actual ray region is open. The remaining
Section 2 input is exactly the physical timelike norm margin on the
initial end. The stationary and ambient-closure extensions are proven. -/
theorem goodSphere_and_rayRegion_open_eventually_of_initial_margin
    (h : ∃ δ > 0, ∃ R₀ : ℝ, ∀ X : SpaceModel, R₀ ≤ ‖X‖ →
      H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X)) (H.T (H.selectedEnd.ι X)) ≤ -δ) :
    ∀ᶠ R : ℝ in atTop, H.GoodSphere R ∧ IsOpen (H.rayRegion R) := by
  obtain ⟨δ,hδ,R₀,h₀⟩ := h
  obtain ⟨R₁,_,h₁⟩ := H.closedTube_eventually
  filter_upwards [H.goodSphere_eventually,eventually_ge_atTop R₀,eventually_ge_atTop R₁] with R hGood hR₀ hR₁
  refine ⟨hGood,H.rayRegion_isOpen_of_margin R (h₁ R hR₁) ?_⟩
  exact H.closedTube_closure_futureTimelike H.actualGenerator_continuousDirection hδ
    (fun X hX => h₀ X (hR₀.trans hX))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.goodSphere_and_rayRegion_open_eventually_of_initial_margin
