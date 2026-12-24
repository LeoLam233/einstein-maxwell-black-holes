import CAUSAL_ACTUAL_PATHCLASS_FIXED_STATION_LIMIT_R2
import DOC_ACTUAL_PATHCLASS_COVER_T2
import DOC_ACTUAL_COVER_ORBIT_CONTINUOUS
import CAUSAL_ACTUAL_ARRIVAL_CLOSED_JOINTS_R2

open Set Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCover_attain_of_fixedStations
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :
    let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ∀ [FirstCountableTopology (actualPathClassCover x0)],
    ∀ (A B : Set (actualPathClassCover x0)) (K : Set H.outside)
      (_hA : IsCompact A) (_hB : IsCompact B) (_hK : IsCompact K)
      (a : ℕ → A) (b : ℕ → B) (t : ℕ → ℝ) (t0 : ℝ),
    Tendsto t atTop (𝓝 t0) →
    ∀ (k : ℕ) (u : ℕ → ℕ → actualPathClassCover x0)
      (U : ℕ → ActualPathCoverChart H.outside) (V N : ℕ → Set H.outside),
    (∀ n, u 0 n = (a n).val ∧ u k n = H.actualCoverOrbitEval x0 (t n) (b n).val) →
    (∀ n j, j ≤ k → actualPathClassProjection x0 (u j n) ∈ K) →
    (∀ j, IsOpen (N j)) → (∀ j, N j ⊆ (U j).site) →
    (∀ j < k, closure (V j) ⊆ N j) →
    (∀ j < k, IsCausallyConvexIn H.g H.timeDirection H.outside (N j)) →
    (∀ j < k, ∀ n, actualPathClassProjection x0 (u j n) ∈ V j ∧
      actualPathClassProjection x0 (u (j+1) n) ∈ V j ∧
      ActualCoverProjectedReach H.g H.timeDirection H.outside
        (actualPathClassProjection x0) (u j n) (u (j+1) n)) →
    ∃ a0 : A, ∃ b0 : B, ActualCoverProjectedReach H.g H.timeDirection H.outside
      (actualPathClassProjection x0) a0.val (H.actualCoverOrbitEval x0 t0 b0.val) := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro hfc A B K hA hB hK a b t t0 ht k u U V N hends hKj hN hNU hcl hconv hedge
  let _ : FirstCountableTopology (actualPathClassCover x0) := hfc
  let _ : FirstCountableTopology H.outside := H.actualExterior_firstCountable
  let _ : T2Space M := H.hausdorff
  let _ : T2Space (actualPathClassCover x0) := actualPathCover_t2 x0
  let p := actualPathClassProjection x0
  have hp := actualPathCoverProjection_continuous x0
  let q (n : ℕ) (i : Fin (k+1)) : K := ⟨p (u i.val n),hKj n i.val (Nat.le_of_lt_succ i.isLt)⟩
  obtain ⟨q0,a0,b0,f,hf,hq,ha,hb⟩ := actualArrivalLabels_joints_subseq K hK A B hA hB q a b
  let x (j : ℕ) : H.outside := if hj : j ≤ k then (q0 ⟨j,Nat.lt_succ_of_le hj⟩).val else p a0.val
  let w (j n : ℕ) := u j (f n)
  have hbase (j : ℕ) (hj : j ≤ k) : Tendsto (p ∘ w j) atTop (𝓝 (x j)) := by
    simpa only [x,w,q,Function.comp_def,dite_eq_left hj] using hq ⟨j,Nat.lt_succ_of_le hj⟩
  have hs : Tendsto (w 0) atTop (𝓝 a0.val) := by
    convert ha using 1
    funext n
    exact (hends (f n)).1
  have ht' : Tendsto (fun n => t (f n)) atTop (𝓝 t0) := ht.comp hf.tendsto_atTop
  have he : Tendsto (w k) atTop (𝓝 (H.actualCoverOrbitEval x0 t0 b0.val)) := by
    have h := H.actualCoverOrbitEval_continuous x0
    have h' := h.continuousAt.tendsto.comp (ht'.prodMk_nhds hb)
    convert h' using 1
    funext n
    exact (hends (f n)).2
  have h0 : p a0.val = x 0 := tendsto_nhds_unique (hp.continuousAt.tendsto.comp hs)
    (hbase 0 (Nat.zero_le _))
  exact ⟨a0,b0,H.actualPathCover_fixedStationLimit x0 k x w a0.val _ h0 hs he
    U V N hN hNU hcl hconv hbase (fun j hj n => hedge j hj (f n))⟩

end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_attain_of_fixedStations
