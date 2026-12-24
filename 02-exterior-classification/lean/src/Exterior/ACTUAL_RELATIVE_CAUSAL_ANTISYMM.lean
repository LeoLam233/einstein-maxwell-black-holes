import DOC_CAUSAL_RESTRICTION_R2

open Set

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Relative strong causality separates a genuine intermediate event
from the two identical endpoints of a purported causal loop. -/
theorem actualRelativeCausal_antisymm [T2Space M]
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (hstrong : StronglyCausalOn g V D) {p q : D}
    (hpq : CausalIn g V D p q) (hqp : CausalIn g V D q p) : p = q := by
  by_contra hne
  have hp : p ∈ ({q}ᶜ : Set D) := by simpa using hne
  obtain ⟨N,_,hpN,hsub,hconv⟩ := hstrong p _ isClosed_singleton.isOpen_compl hp
  have hqN := hconv p hpN p hpN q hpq hqp
  exact (hsub hqN) (by simp)

/-- Forget only the relative-image condition, not the actual metric,
velocity, or ambient causal curve. -/
theorem actualRelativeCausal_to_ambient
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M) {p q : D}
    (h : CausalIn g V D p q) : CausalReach g V p.val q.val := by
  change Relation.ReflTransGen (CausalPieceIn g V D) p q at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hpq ih =>
    obtain ⟨c,h0,h1,_,hc,hvel⟩ := hpq
    exact ih.tail ⟨c,h0,h1,hc,hvel⟩

end EMClassification

#print axioms EMClassification.actualRelativeCausal_antisymm
#print axioms EMClassification.actualRelativeCausal_to_ambient
