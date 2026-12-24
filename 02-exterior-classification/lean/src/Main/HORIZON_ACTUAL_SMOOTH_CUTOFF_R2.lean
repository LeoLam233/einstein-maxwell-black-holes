import NULL_AREA_ACTUAL_PAST_EXHAUSTION
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Real smooth cutoff on the original ambient spacetime. It equals
one on the closed test core and vanishes outside the prescribed
compact neighborhood; no compactness of the full horizon is used. -/
theorem ClassificationInput.actualSmoothCompactCutoff
    (H : ClassificationInput (M:=M) (S:=S)) {A K : Set M}
    (hA : IsClosed A) (hK : IsCompact K) (hAK : A ⊆ interior K) :
    ∃ f : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ K ∧ (∀ᶠ x in 𝓝ˢ A, f x = 1) ∧ ∀ x, f x ∈ Icc (0:ℝ) 1 := by
  let _ : T2Space M := H.hausdorff
  let _ : SecondCountableTopology M := H.secondCountable
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  obtain ⟨f,hf,hzero,hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior STModel (n:=(⊤ : ENat)) hA hAK
  have hsup : support (f : M → ℝ) ⊆ K := by
    intro x hx
    by_contra h
    exact hx (hzero x h)
  have ht : tsupport (f : M → ℝ) ⊆ K := closure_minimal hsup hK.isClosed
  exact ⟨f,f.contMDiff,hK.of_isClosed_subset isClosed_closure ht,ht,hf,hrange⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSmoothCompactCutoff
