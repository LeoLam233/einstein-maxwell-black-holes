import TOD6_OTHER_END_ACTUAL_NONCOALESCING_SAME_SITE_CONTRADICTION_R5
open Set Filter Function
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The exact same native four eigenline and two Killing tangency
equations, in the one actual spatial marking all along the sequence. -/
def OriginalKIDEndContext.otherEndNativeTrueCornerPhase
    (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (x a b : ℕ → SpaceModel) (s : ℝ) (α β γ δ : ℕ → ℝ) : Prop :=
  let k : ℕ → Ix4 → ℝ := fun n => Fin.cases 1 (fun i : Ix3 => a n i)
  let m : ℕ → Ix4 → ℝ := fun n => Fin.cases 1 (fun i : Ix3 => b n i)
  let G := fun n => Q.actualOtherEndNativeFrameMetric (x n)
  let F := fun n => Q.actualOtherEndNativeKillingSkewMatrix (x n)
  let D := fun n => Tod4.physicalPointDual (G n) (F n) s
  (∀ j, ∀ᶠ n in atTop, ∑ i, k n i*F n i j = α n*(∑ i, k n i*G n i j)) ∧
  (∀ j, ∀ᶠ n in atTop, ∑ i, m n i*F n i j = β n*(∑ i, m n i*G n i j)) ∧
  (∀ j, ∀ᶠ n in atTop, ∑ i, k n i*D n i j = γ n*(∑ i, k n i*G n i j)) ∧
  (∀ j, ∀ᶠ n in atTop, ∑ i, m n i*D n i j = δ n*(∑ i, m n i*G n i j)) ∧
  (∀ᶠ n in atTop, ∑ i, Q.normOriginalKIDValueVec (x n) i*k n i = 0) ∧
  (∀ᶠ n in atTop, ∑ i, Q.normOriginalKIDValueVec (x n) i*m n i = 0)

theorem OriginalKIDEndContext.other_end_actual_true_corner_phase_preserved_by_same_subsequence
    (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (x a b : ℕ → SpaceModel) (s : ℝ) (α β γ δ : ℕ → ℝ)
    (h : Q.otherEndNativeTrueCornerPhase x a b s α β γ δ)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    Q.otherEndNativeTrueCornerPhase (x ∘ σ) (a ∘ σ) (b ∘ σ) s
      (α ∘ σ) (β ∘ σ) (γ ∘ σ) (δ ∘ σ) := by
  unfold OriginalKIDEndContext.otherEndNativeTrueCornerPhase at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨fun j => hσ.eventually (h1 j),fun j => hσ.eventually (h2 j),
    fun j => hσ.eventually (h3 j),fun j => hσ.eventually (h4 j),hσ.eventually h5,hσ.eventually h6⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_true_corner_phase_preserved_by_same_subsequence