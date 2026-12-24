import TOD4_S1_ACTUAL_GLOBAL_NORMALIZED_PHASE_HALF_LINE_NO_ENDPOINT_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The one original integral clock changes the physical compact
half-line to an actual unit-phase half-line. The kernel only sees
the original nonempty positive times; the artificial extension
of the scalar clock to negative times plays no geometric role. -/
theorem ClassificationInput.actualS1_global_same_clock_feeds_original_compact_phase_half_line
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M)→TVec x)
    (γ : ℝ→M) (K : Set M) (F ψ : ℝ→ℝ)
    (SM : StrictMono F) (F0 : F 0=0) (R : ∀ s,F (ψ s)=s)
    (geom : ∀ t>0,∃ c : ℝ→M×SpaceTimeModel,
      (∀ᶠ s in 𝓝 (F t),H.OriginalNormalizedNullAt O c s ∧
        (⟨c s⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K) ∧
      (Prod.fst∘c)=ᶠ[𝓝 (F t)](γ∘ψ)) :
    ∃ c : ℝ→M×SpaceTimeModel,
      (∀ t≥0,(c t).1=γ (ψ (t+1))) ∧
      (∀ t≥0,H.OriginalNormalizedNullAt O c t) ∧
      (∀ t≥0,(⟨c t⟩ : OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O K) := by
  apply H.actualS1_same_arclength_path_gives_complete_positive_physical_phase O (γ∘ψ) K
  intro s S
  have e : 0<ψ s := by
    apply SM.lt_iff_lt.mp
    rwa [F0,R]
  simpa only [R] using geom (ψ s) e

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_global_same_clock_feeds_original_compact_phase_half_line
