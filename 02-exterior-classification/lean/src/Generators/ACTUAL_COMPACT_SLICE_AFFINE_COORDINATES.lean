import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_COMPACT_SLICE_PREIMAGE
import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_CLOCK_LOCAL_PULLBACK

open Set
open scoped Manifold
namespace EMClassification

variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace B]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- On a finite chosen original-coordinate buffer box, the compact
    preimage of the same original cut remains compact when written in
    (affine t, screen b, rescaled height u). -/
theorem ClassificationInput.actual_compact_slice_preimage_in_affine_coordinates
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (κ : ℝ → ℝ) (hκ : Continuous κ)
    (Ψ : ℝ × (B × ℝ) → M) (K : Set (ℝ × (B × ℝ))) (hK : IsCompact K)
    (hΨ : ContinuousOn Ψ K) (hIn : MapsTo Ψ K H.outside) :
    let A : ℝ × (B × ℝ) → ℝ × (B × ℝ) := fun q =>
      (horizonGeneratorAffineClock κ q.1, q.2.1,
        q.2.2 / horizonGeneratorAffineFactor κ q.1)
    IsCompact (A '' {q | q ∈ K ∧ Ψ q ∈ Subtype.val '' H.actualExteriorSectionComponent x}) := by
  dsimp only
  apply (H.actual_tube_compact_slice_preimage x K hK Ψ hΨ hIn).image
  have hP : Continuous (horizonGeneratorAffineFactor κ) :=
    continuous_iff_continuousAt.mpr fun s => (horizon_generator_affine_factor_derivative κ hκ s).continuousAt
  have hT : Continuous (horizonGeneratorAffineClock κ) :=
    continuous_iff_continuousAt.mpr fun s => (horizon_generator_affine_clock_derivative κ hκ s).continuousAt
  exact (hT.comp continuous_fst).prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).div (hP.comp continuous_fst) (fun q =>
      (horizon_generator_affine_factor_positive κ q.1).ne')))

end EMClassification
#print axioms EMClassification.ClassificationInput.actual_compact_slice_preimage_in_affine_coordinates