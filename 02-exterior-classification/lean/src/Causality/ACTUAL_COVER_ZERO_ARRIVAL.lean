import CAUSAL_ACTUAL_COVER_PROJECTED_REACH
import DOC_ACTUAL_CAUSAL_PIECE_ENDPOINT_NE

open Set
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Strong causality on the actual base rules out a connector between
distinct sheets of the same fiber. This does not assert injectivity
of the cover projection on arbitrary fibers. -/
theorem actualCoverProjectedReach_eq_of_projection_eq [T2Space M]
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (hs : StronglyCausalOn g V D) (p : Y → D) {a b : Y}
    (h : ActualCoverProjectedReach g V D p a b) (hproj : p a = p b) : a = b := by
  change Relation.ReflTransGen (ActualCoverProjectedPiece g V D p) a b at h
  induction h with
  | refl => rfl
  | @tail b z hab hbz _ =>
    have hforward := actualCoverProjectedReach_forget g V D p hab
    have hlast := actualCoverProjectedPiece_forget g V D p hbz
    have hback : CausalIn g V D (p b) (p a) :=
      hproj.symm ▸ (Relation.ReflTransGen.single hlast)
    have he := actualRelativeCausal_antisymm g V D hs hforward hback
    exact False.elim ((actualRelativeCausalPiece_endpoint_ne g V D hs hlast)
      (he.symm.trans hproj))

/-- At arrival time zero both endpoints project to the real acausal cut.
The only possible lifted reach is reflexive, so no connection can run
between distinct lifted copies of that cut at zero time. -/
theorem actualCoverProjectedReach_eq_of_cut_membership [T2Space M]
    (g : MetricField M) (V : (x : M) → TVec x) (D C : Set M)
    (hs : StronglyCausalOn g V D) (hC : Acausal g V C)
    (p : Y → D) {a b : Y} (ha : (p a).val ∈ C) (hb : (p b).val ∈ C)
    (h : ActualCoverProjectedReach g V D p a b) : a = b := by
  have hbase := actualCoverProjectedReach_forget g V D p h
  have hambient := actualRelativeCausal_to_ambient g V D hbase
  exact actualCoverProjectedReach_eq_of_projection_eq g V D hs p h
    (Subtype.ext (hC _ ha _ hb hambient))

end EMClassification

#print axioms EMClassification.actualCoverProjectedReach_eq_of_projection_eq
#print axioms EMClassification.actualCoverProjectedReach_eq_of_cut_membership
