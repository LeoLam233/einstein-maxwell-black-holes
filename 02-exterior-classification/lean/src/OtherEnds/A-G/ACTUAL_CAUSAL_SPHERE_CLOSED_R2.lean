import TOD6_OTHER_END_CAUSAL_FRONT_COMPACT_ATTAINMENT
import DOC_ACTUAL_RELATIVE_CAUSAL_CLOSED_GRAPH_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Joint closed graph of actual causal arrivals to a compact
stationary sphere; the time parameter is not frozen before closure. -/
theorem ClassificationInput.other_end_actual_causal_sphere_arrival_joint_closed
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (hB : IsCompact B) :
    let φ := stationaryRestriction H.flow H.outside H.outside_stationary
    IsClosed {z : ℝ × H.outside | ∃ q ∈ B,
      CausalIn H.g H.timeDirection H.outside z.2 (φ z.1 q)} := by
  dsimp only
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let _ : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB
  let F : ℝ × H.outside → H.outside := fun z => φ z.1 z.2
  have hF : Continuous F := continuous_snd.comp H.actualOrbitActionMap_continuous
  let map : ((ℝ × H.outside) × ↥B) → H.outside × H.outside :=
    fun z => (z.1.2,F (z.1.1,z.2))
  have hMap : Continuous map :=
    (continuous_snd.comp continuous_fst).prodMk
      (hF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have hClosed := H.actualRelativeCausal_closedGraph.preimage hMap
  have h := other_end_causal_front_closed_over_original_compact_sphere
    (fun (z : ℝ × H.outside) (q : ↥B) => CausalIn H.g H.timeDirection H.outside z.2 (φ z.1 q)) hClosed
  convert h using 1
  ext z
  constructor
  · rintro ⟨q,hq,hC⟩
    exact ⟨⟨q,hq⟩,hC⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,q.2,hq⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_causal_sphere_arrival_joint_closed