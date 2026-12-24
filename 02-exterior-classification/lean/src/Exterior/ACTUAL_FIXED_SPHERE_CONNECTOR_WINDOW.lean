import DOC_ACTUAL_FIXED_END_CYLINDER_R2
import DOC_ACTUAL_PROJECTED_CONNECTOR_DIAMOND

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- An actual first-arrival family with times in a fixed bounded window
projects into one compact causal diamond in the original exterior. -/
theorem ClassificationInput.actualFixedSphereConnectors_compactDiamond
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R) (B : ℝ) :
    let A : Set H.outside := Subtype.val ⁻¹'
      (H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R})
    let φ := stationaryRestriction H.flow H.outside H.outside_stationary
    ∃ D : Set H.outside, IsCompact D ∧
      ∀ p ∈ A, ∀ q ∈ A, ∀ t ∈ Icc (0 : ℝ) B, ∀ r : H.outside,
        CausalIn H.g H.timeDirection H.outside p r →
        CausalIn H.g H.timeDirection H.outside r (φ t q) → r ∈ D := by
  let A : Set H.outside := Subtype.val ⁻¹'
    (H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R})
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let F : ℝ × H.outside → H.outside := fun u => φ u.1 u.2
  let K := A ∪ F '' (Icc (0 : ℝ) B ×ˢ A)
  have hA : IsCompact A := (H.actualFixedEndSphere_compact hR).1
  have hF : Continuous F := continuous_snd.comp H.actualOrbitActionMap_continuous
  have hK : IsCompact K := hA.union ((isCompact_Icc.prod hA).image hF)
  obtain ⟨D,hD,h⟩ := H.actualProjectedConnectors_compactDiamond x hx K hK
  refine ⟨D,hD,?_⟩
  intro p hp q hq t ht r hpr hrq
  have hpK : p ∈ K := Or.inl hp
  have hqK : φ t q ∈ K := Or.inr ⟨(t,q),⟨ht,hq⟩,rfl⟩
  exact h p hpK (φ t q) hqK r hpr hrq

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFixedSphereConnectors_compactDiamond
