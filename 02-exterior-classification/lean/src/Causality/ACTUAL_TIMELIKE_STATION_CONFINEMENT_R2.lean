import DOC_CAUSAL_RESTRICTION_R2

open Set
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Confinement does not weaken the supplied strict jet: the whole
original written timelike piece stays in the actual convex station.
In particular the same piece can be lifted through its sheet inverse. -/
theorem actualTimelikeWrittenPiece_mapsTo_station
    (g : MetricField M) (V : (x : M) → TVec x) (A : Set M)
    (N : Set ↑(chronoPast g V A ∩ chronoFuture g V A))
    (hN : IsCausallyConvexIn g V (chronoPast g V A ∩ chronoFuture g V A) N)
    {p q : (↑(chronoPast g V A ∩ chronoFuture g V A))}
    (hp : p ∈ N) (hq : q ∈ N) (c : ℝ → M)
    (h0 : c 0 = p.val) (h1 : c 1 = q.val)
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c t ∧ FutureTimelike g V (c t) (velocity c t)) :
    MapsTo c (Icc (0 : ℝ) 1) (Subtype.val '' N) := by
  intro t ht
  by_cases hz : t = 0
  · subst t
    exact ⟨p,hp,h0.symm⟩
  by_cases ho : t = 1
  · subst t
    exact ⟨q,hq,h1.symm⟩
  have ht0 := lt_of_le_of_ne ht.1 (Ne.symm hz)
  have ht1 := lt_of_le_of_ne ht.2 ho
  have hl := timelikePiece_positiveAffineCut g V c (a:=0) (b:=t)
    le_rfl ht0 ht.2 hc hv
  have hr := timelikePiece_positiveAffineCut g V c (a:=t) (b:=1)
    ht.1 ht1 le_rfl hc hv
  rw [h0] at hl
  rw [h1] at hr
  have hL : Chronological g V p.val (c t) := Relation.TransGen.single hl
  have hR : Chronological g V (c t) q.val := Relation.TransGen.single hr
  have hzD := chronoPastFuture_mem_of_between g V A p.property q.property hL hR
  let z : ↑(chronoPast g V A ∩ chronoFuture g V A) := ⟨c t,hzD⟩
  exact ⟨z,hN p hp q hq z
    (chronological_to_relative_actual g V A hL p.property hzD)
    (chronological_to_relative_actual g V A hR hzD q.property),rfl⟩

end EMClassification

#print axioms EMClassification.actualTimelikeWrittenPiece_mapsTo_station
