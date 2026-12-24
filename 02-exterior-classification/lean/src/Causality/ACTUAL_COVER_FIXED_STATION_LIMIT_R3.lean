import CAUSAL_ACTUAL_COVER_ASSEMBLE_STATION_STEPS
import DOC_ACTUAL_RELATIVE_CAUSAL_CLOSED_GRAPH_R2

open Set Filter
open scoped Topology Manifold
namespace EMClassification

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Assembly over the true original base causal graph. The small open
sheet family is supplied on each station (restricted from the actual
cover), with its own dependent fiber type. No compactness in the full
cover and no recourse to weak limit parametrizations enters here. -/
theorem ClassificationInput.actualCoverProjectedReach_fixedStationLimit
    (H : ClassificationInput (M:=M) (S:=S))
    (p : Y → H.outside) (hp : Continuous p)
    (k : ℕ) (x : ℕ → H.outside) (u : ℕ → ℕ → Y)
    (a b : Y) (ha : p a = x 0)
    (hstart : Tendsto (u 0) atTop (𝓝 a))
    (hend : Tendsto (u k) atTop (𝓝 b))
    (V N : ℕ → Set H.outside)
    (hcl : ∀ j < k, closure (V j) ⊆ N j)
    (hconv : ∀ j < k, IsCausallyConvexIn H.g H.timeDirection H.outside (N j))
    (hbase : ∀ j ≤ k, Tendsto (p ∘ u j) atTop (𝓝 (x j)))
    (hedge : ∀ j < k, ∀ n,
      p (u j n) ∈ V j ∧ p (u (j+1) n) ∈ V j ∧
        ActualCoverProjectedReach H.g H.timeDirection H.outside p (u j n) (u (j+1) n))
    {I : ℕ → Type*} (W : ∀ j, I j → Set Y)
    (hW : ∀ j < k, ∀ i, IsOpen (W j i))
    (hdis : ∀ j < k, Pairwise fun i l => Disjoint (W j i) (W j l))
    (hcover : ∀ j < k, p ⁻¹' N j ⊆ ⋃ i, W j i)
    (hmap : ∀ j < k, ∀ i, MapsTo p (W j i) (N j))
    (q : ∀ j, I j → (Subtype.val '' N j : Set M) → Y)
    (hq : ∀ j < k, ∀ i, Continuous (q j i))
    (hqr : ∀ j < k, ∀ i z, (p (q j i z)).val = z.val)
    (hql : ∀ j < k, ∀ i y, y ∈ W j i → ∀ z,
      z.val = (p y).val → q j i z = y) :
    ActualCoverProjectedReach H.g H.timeDirection H.outside p a b := by
  refine actualCoverProjectedReach_assembleClosedSteps H.g H.timeDirection H.outside p
    k x u a b ha hstart hend ?_
  intro j hj y hy hyt
  have hleft : x j ∈ N j := hcl j hj
    (isClosed_closure.mem_of_tendsto (hbase j hj.le)
      (Eventually.of_forall fun n => subset_closure (hedge j hj n).1))
  have hright : x (j+1) ∈ N j := hcl j hj
    (isClosed_closure.mem_of_tendsto (hbase (j+1) (Nat.succ_le_of_lt hj))
      (Eventually.of_forall fun n => subset_closure (hedge j hj n).2.1))
  have hyN : y ∈ p ⁻¹' N j := by
    change p y ∈ N j
    rw [hy]
    exact hleft
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover j hj hyN)
  exact actualCoverProjectedReach_closedStationStep H.g H.timeDirection H.outside p
    H.actualRelativeCausal_closedGraph (N j) (hconv j hj) (W j) (hW j hj)
      (hdis j hj) (hcover j hj) i _ rfl (q j i) (hq j hj i) (hqr j hj i)
      (hmap j hj i) (hql j hj i) hi (x (j+1)) hright hyt
      (hp.continuousAt.tendsto.comp hyt) (hbase (j+1) (Nat.succ_le_of_lt hj))
      (Eventually.of_forall fun n => ⟨hcl j hj (subset_closure (hedge j hj n).1),
        hcl j hj (subset_closure (hedge j hj n).2.1),(hedge j hj n).2.2⟩)

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCoverProjectedReach_fixedStationLimit
