import TOD6_OTHER_END_ACTUAL_HIT_ADMITTED_BOREL_RESTRICTION
import TOD6_OTHER_END_ACTUAL_ORIGINAL_CUT_SINGLE_HIT
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time : ℝ}

def otherEndActualHitSphereLabels (H : ClassificationInput (M:=M) (S:=S))
    (x₀ : H.outside) (hR : H.R < R) (time : ℝ) (V : Set M) : Set ActualEndUnitSphere :=
  {a | ∃ s, H.admittedRay x₀ hR time a s ∧ H.sphereRayEndpoint R time (s,a) ∈ V}

theorem other_end_actual_hit_labels_borel_if_actual_local_time_read
    (hs : H.GoodSphere R) (T : Set M) (hT : MeasurableSet T)
    (hLocal : ∀ a ∈ H.otherEndActualHitSphereLabels x₀ hR time T,
      ∃ U : Set ActualEndUnitSphere, IsOpen U ∧ a ∈ U ∧
      ∃ τ : ActualEndUnitSphere → ℝ, Measurable τ ∧
        ∀ b ∈ U, b ∈ H.otherEndActualHitSphereLabels x₀ hR time T ↔
          H.admittedRay x₀ hR time b (τ b) ∧ H.sphereRayEndpoint R time (τ b,b) ∈ T) :
    MeasurableSet (H.otherEndActualHitSphereLabels x₀ hR time T) := by
  apply measurableSet_from_local_basis (isBasis_countableBasis _) (countable_countableBasis _)
  intro a ha
  obtain ⟨U,ho,haU,τ,hτ,hRead⟩ := hLocal a ha
  refine ⟨U,ho,haU,?_⟩
  have hMeas := other_end_actual_hit_chart_restricts_to_measurable_admitted_labels (H:=H) (x₀:=x₀) (hR:=hR) (time:=time)
    U ho.measurableSet (fun b => (τ b,b)) (hτ.prodMk measurable_id) hs T hT
  have hEq : U ∩ H.otherEndActualHitSphereLabels x₀ hR time T =
      {b ∈ U | H.admittedRay x₀ hR time b (τ b) ∧ H.sphereRayEndpoint R time (τ b,b) ∈ T} := by
    ext b
    exact ⟨fun h => ⟨h.1,(hRead b h.1).mp h.2⟩,fun h => ⟨h.1,(hRead b h.1).mpr h.2⟩⟩
  rw [hEq]
  exact hMeas

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_hit_labels_borel_if_actual_local_time_read