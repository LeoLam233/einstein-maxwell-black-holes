import CAUSAL_ACTUAL_COVER_ATTAIN_FIXED_STATIONS_R4
import DOC_ACTUAL_PATHCLASS_COVER_FIRST_COUNTABLE
import DOC_ACTUAL_CAUSAL_STATION_CORES
import CAUSAL_ACTUAL_COVER_FIXED_DIAMOND_WORD_R2

open Set Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCover_attain_of_compactDiamond
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ∀ (A B : Set (actualPathClassCover x0)) (K : Set H.outside),
    IsCompact A → IsCompact B → IsCompact K →
    ∀ (a : ℕ → A) (b : ℕ → B) (t : ℕ → ℝ) (t0 : ℝ),
    Tendsto t atTop (𝓝 t0) →
    (∀ n, ActualCoverProjectedReach H.g H.timeDirection H.outside
      (actualPathClassProjection x0) (a n).val (H.actualCoverOrbitEval x0 (t n) (b n).val)) →
    (∀ n r, CausalIn H.g H.timeDirection H.outside (actualPathClassProjection x0 (a n).val) r →
      CausalIn H.g H.timeDirection H.outside r
        (actualPathClassProjection x0 (H.actualCoverOrbitEval x0 (t n) (b n).val)) → r ∈ K) →
    ∃ a0 : A, ∃ b0 : B, ActualCoverProjectedReach H.g H.timeDirection H.outside
      (actualPathClassProjection x0) a0.val (H.actualCoverOrbitEval x0 t0 b0.val) := by
  classical
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : FirstCountableTopology H.outside := H.actualExterior_firstCountable
  let _ : FirstCountableTopology (actualPathClassCover x0) := actualPathCover_firstCountable x0
  dsimp only
  intro A B K hA hB hK a b t t0 ht hpath hdiamond
  let p := actualPathClassProjection x0
  have hp := actualPathCoverProjection_continuous x0
  have hchart (x : H.outside) : ∃ U : ActualPathCoverChart H.outside, x ∈ U.site := by
    obtain ⟨U,hU,_⟩ := actualPathCoverChart_contains_small_center x univ isOpen_univ (mem_univ _)
    exact ⟨U,hU ▸ U.center.property⟩
  choose U hU using hchart
  obtain ⟨T,N,V,hcover,hlocal⟩ := H.actualCausalStationCores K hK
    (fun x => (U x.val).site) (fun x => (U x.val).isOpen_site) (fun x => hU x.val)
  have hcover' : K ⊆ ⋃ i : ↥T, V i.val := by
    intro x hx
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hcT,hcV⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨c,hcT⟩,hcV⟩
  obtain ⟨l,f,u,hf,_,hends,hKj,hedge⟩ :=
    actualCoverProjectedReach_fixedDiamondWord H.g H.timeDirection H.outside p hp K
      (fun i : ↥T => V i.val) (fun i => (hlocal i.val).2.2.2.2.1) hcover'
      (fun n => (a n).val) (fun n => H.actualCoverOrbitEval x0 (t n) (b n).val)
      hpath hdiamond
  let U' (j : ℕ) : ActualPathCoverChart H.outside :=
    if hj : j < l.length then U (l[j]'hj).val.val else U x0
  let N' (j : ℕ) : Set H.outside := if hj : j < l.length then N (l[j]'hj).val else ∅
  let V' (j : ℕ) : Set H.outside := if hj : j < l.length then V (l[j]'hj).val else ∅
  refine H.actualCover_attain_of_fixedStations x0 A B K hA hB hK
    (a ∘ f) (b ∘ f) (t ∘ f) t0 (ht.comp hf.tendsto_atTop)
    l.length u U' V' N' hends hKj ?_ ?_ ?_ ?_ ?_
  · intro j
    by_cases hj : j < l.length
    · simpa only [N',dite_eq_left hj] using (hlocal (l[j]'hj).val).1
    · simp only [N',dite_eq_right hj,isOpen_empty]
  · intro j
    by_cases hj : j < l.length
    · simpa only [N',U',dite_eq_left hj] using (hlocal (l[j]'hj).val).2.2.1
    · simp only [N',dite_eq_right hj,empty_subset]
  · intro j hj
    simpa only [V',N',dite_eq_left hj] using (hlocal (l[j]'hj).val).2.2.2.2.2.2
  · intro j hj
    simpa only [N',dite_eq_left hj] using (hlocal (l[j]'hj).val).2.2.2.1
  · intro j hj n
    simpa only [V',dite_eq_left hj] using hedge n j hj

end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_attain_of_compactDiamond
