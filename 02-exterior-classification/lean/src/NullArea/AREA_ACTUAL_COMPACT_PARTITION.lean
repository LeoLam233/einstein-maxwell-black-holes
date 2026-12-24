import NULL_AREA_ACTUAL_FINITE_CUTOFFS_R3
import NULL_AREA_SMOOTH_PARTITION_R3

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Compact physical test supports admit a finite smooth partition
supported inside their original graph-box cover. -/
theorem ClassificationInput.actualCompact_partition
    (H : ClassificationInput (M:=M) (S:=S)) {C : Set M} (hC : IsCompact C)
    (O : C → Set M) (hO : ∀ p, IsOpen (O p)) (hp : ∀ p, p.val ∈ O p) :
    ∃ (w : C → M → ℝ) (N : Finset C),
      (∀ p ∈ N, ContMDiff STModel 𝓘(ℝ) ∞ (w p) ∧ HasCompactSupport (w p) ∧
        tsupport (w p) ⊆ O p ∧ ∀ x, 0 ≤ w p x) ∧
      ∀ x ∈ C, ∑ p ∈ N, w p x = 1 := by
  classical
  obtain ⟨b,N,hb,hc⟩ := H.actualFiniteCoverCutoffs hC O hO hp
  obtain ⟨w,hw,hSum⟩ := nullArea_partition_from_bumps N b
    (fun j => ⟨(hb j).1,(hb j).2.1,(hb j).2.2.2⟩)
  refine ⟨w,N,?_,?_⟩
  · intro p hp'
    have h := hw p hp'
    exact ⟨h.1,h.2.1,h.2.2.1.trans (hb p).2.2.1,h.2.2.2⟩
  · intro x hx
    obtain ⟨p,hpN,hp₁⟩ := hc x hx
    rw [hSum,Finset.prod_eq_zero hpN (by simp [hp₁]),sub_zero]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualCompact_partition
