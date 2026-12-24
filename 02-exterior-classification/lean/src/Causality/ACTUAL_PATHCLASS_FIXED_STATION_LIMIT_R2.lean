import DOC_ACTUAL_PATHCLASS_STATION_INVERSE
import CAUSAL_ACTUAL_COVER_FIXED_STATION_LIMIT_R3
import DOC_ACTUAL_EXTERIOR_BASE_CHARTED

open Set Filter
open scoped Topology Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualPathCover_fixedStationLimit
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :
    let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ∀ [T2Space (actualPathClassCover x0)],
    ∀ (k : ℕ) (x : ℕ → H.outside) (u : ℕ → ℕ → actualPathClassCover x0)
      (a b : actualPathClassCover x0),
    actualPathClassProjection x0 a = x 0 →
    Tendsto (u 0) atTop (𝓝 a) → Tendsto (u k) atTop (𝓝 b) →
    ∀ (U : ℕ → ActualPathCoverChart H.outside) (V N : ℕ → Set H.outside),
    (∀ j, IsOpen (N j)) → (∀ j, N j ⊆ (U j).site) →
    (∀ j < k, closure (V j) ⊆ N j) →
    (∀ j < k, IsCausallyConvexIn H.g H.timeDirection H.outside (N j)) →
    (∀ j ≤ k, Tendsto (actualPathClassProjection x0 ∘ u j) atTop (𝓝 (x j))) →
    (∀ j < k, ∀ n, actualPathClassProjection x0 (u j n) ∈ V j ∧
      actualPathClassProjection x0 (u (j+1) n) ∈ V j ∧
      ActualCoverProjectedReach H.g H.timeDirection H.outside
        (actualPathClassProjection x0) (u j n) (u (j+1) n)) →
    ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0) a b := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro hT k x u a b ha hstart hend U V N ho hNU hcl hconv hbase hedge
  let _ : T2Space (actualPathClassCover x0) := hT
  let p := actualPathClassProjection x0
  let I (j : ℕ) := Path.Homotopic.Quotient x0 (U j).center.val
  let W0 (j : ℕ) (i : I j) :=
    actualPathClassSheet x0 (U j).center.val (U j).site (U j).classLeg i
  let W (j : ℕ) (i : I j) := W0 j i ∩ p ⁻¹' N j
  have hp := actualPathCoverProjection_continuous x0
  refine H.actualCoverProjectedReach_fixedStationLimit p hp k x u a b ha hstart hend
    V N hcl hconv hbase hedge W ?_ ?_ ?_ ?_
    (fun j i => actualPathCoverStationInverse H.outside x0 (U j) (N j) (hNU j) i)
    ?_ ?_ ?_
  · intro j _ i
    have h0 : IsOpen (W0 j i) := (actualPathCoverSheets_basis x0).isOpen ⟨U j,i,rfl⟩
    exact h0.inter ((ho j).preimage hp)
  · intro j _ i l hil
    exact (actualPathClassSheet_disjoint x0 (U j).center.val (U j).site
      (U j).classLeg hil).mono inter_subset_left inter_subset_left
  · intro j _ y hy
    have hyU : y ∈ p ⁻¹' (U j).site := hNU j hy
    rw [actualPathClassSheet_cover] at hyU
    obtain ⟨i,hi⟩ := mem_iUnion.mp hyU
    exact mem_iUnion.mpr ⟨i,hi,hy⟩
  · intro j _ i y hy
    exact hy.2
  · intro j _ i
    exact actualPathCoverStationInverse_continuous H.outside x0 (U j) (N j) (hNU j) i
  · intro j _ i z
    exact actualPathCoverStationInverse_projection H.outside x0 (U j) (N j) (hNU j) i z
  · intro j _ i y hy z hz
    exact actualPathCoverStationInverse_left H.outside x0 (U j) (N j)
      (hNU j) i y hy.1 z hz

end EMClassification
#print axioms EMClassification.ClassificationInput.actualPathCover_fixedStationLimit
