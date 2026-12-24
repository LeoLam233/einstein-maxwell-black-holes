import TOD6_HORIZON_GENERATOR_ACTUAL_SECTION_RELATIVELY_CLOSED
import TOD6_HORIZON_GENERATOR_UNIFORM_ANNULUS_EXCLUSION

open Set Filter Metric
open scoped Manifold Topology
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The compact space B stores the orthonormal frame data and the full
positive radial annulus. The map lands in the original exterior, so
relative closedness concerns the identical exterior component S₀. -/
theorem ClassificationInput.horizon_generator_actual_section_annular_collar
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    {E B : Type*} [NormedAddCommGroup E] [TopologicalSpace B] [CompactSpace B]
    {R : ℝ} (hR : 0 < R)
    (ψ : (ball (0:E) R : Set E) × B → H.outside) (hψ : Continuous ψ)
    (hzero : ∀ b, ψ (⟨0,mem_ball_self hR⟩,b) ∉ H.actualExteriorSectionComponent x) :
    ∃ ε > 0, ∀ y : (ball (0:E) R : Set E), ‖(y:E)‖ < ε →
      ∀ b, ψ (y,b) ∉ H.actualExteriorSectionComponent x := by
  let Y := (ball (0:E) R : Set E)
  let y₀ : Y := ⟨0,mem_ball_self hR⟩
  let Z := ψ ⁻¹' H.actualExteriorSectionComponent x
  have hZ : IsClosed Z := H.original_tube_section_preimage_isClosed x ψ hψ
  have hClosed : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace Z hZ
  have h0 : y₀ ∈ (Prod.fst '' Z)ᶜ := by
    rintro ⟨⟨y,b⟩,hz,hy⟩
    change y = y₀ at hy
    subst y
    exact hzero b hz
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds h0)
  refine ⟨ε,hε,?_⟩
  intro y hy b hb
  have hy' : y ∈ ball y₀ ε := by
    change dist (y:E) (0:E) < ε
    simpa only [dist_zero_right] using hy
  exact hsub hy' ⟨(y,b),hb,rfl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.horizon_generator_actual_section_annular_collar