import HORIZON_ACTUAL_SMOOTH_CUTOFF_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
include H

theorem actualSmoothCutoff_inside {O : Set M} (hO : IsOpen O) {p : M} (hp : p ∈ O) :
    ∃ f : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ᶠ x in 𝓝 p, f x = 1) ∧ ∀ x, f x ∈ Icc (0:ℝ) 1 := by
  let _ : T2Space M := H.hausdorff
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  obtain ⟨K,hK,hpk,hKO⟩ := exists_compact_subset hO hp
  have hsub : ({p} : Set M) ⊆ interior K := singleton_subset_iff.mpr hpk
  obtain ⟨f,hf,hc,hs,he,hr⟩ := H.actualSmoothCompactCutoff isClosed_singleton hK hsub
  exact ⟨f,hf,hc,hs.trans hKO,by simpa using he,hr⟩

/-- Local cutoff data for an arbitrary genuine cover of the compact
tested set. The finite index set covers by regions where a bump is
identically one, not merely nonzero. -/
theorem actualFiniteCoverCutoffs {C : Set M} (hC : IsCompact C)
    (O : C → Set M) (hO : ∀ p, IsOpen (O p)) (hp : ∀ p, p.val ∈ O p) :
    ∃ (b : C → M → ℝ) (N : Finset C),
      (∀ p, ContMDiff STModel 𝓘(ℝ) ∞ (b p) ∧ HasCompactSupport (b p) ∧
        tsupport (b p) ⊆ O p ∧ ∀ x, b p x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ C, ∃ p ∈ N, b p x = 1 := by
  classical
  choose b hb hc hs ho hr using fun p => H.actualSmoothCutoff_inside (hO p) (hp p)
  let U := fun p : C => interior {x | b p x = 1}
  have hU (p : C) : p.val ∈ U p := mem_interior_iff_mem_nhds.mpr (ho p)
  obtain ⟨N,hN⟩ := hC.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hU ⟨x,hx⟩⟩)
  refine ⟨b,N,fun p => ⟨hb p,hc p,hs p,hr p⟩,?_⟩
  intro x hx
  obtain ⟨p,h⟩ := mem_iUnion.mp (hN hx)
  obtain ⟨hp',hx'⟩ := mem_iUnion.mp h
  have hr' : x ∈ {y : M | b p y = 1} := interior_subset hx'
  exact ⟨p,hp',hr'⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSmoothCutoff_inside
#print axioms EMClassification.ClassificationInput.actualFiniteCoverCutoffs
