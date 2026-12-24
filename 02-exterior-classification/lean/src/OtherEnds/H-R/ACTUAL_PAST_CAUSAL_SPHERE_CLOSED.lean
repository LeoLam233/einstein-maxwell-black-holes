import TOD6_OTHER_END_ACTUAL_PAST_ARRIVAL_NONEMPTY_BDD
import TOD6_OTHER_END_ACTUAL_CAUSAL_SPHERE_CLOSED_R2
import TOD6_OTHER_END_ACTUAL_ARRIVAL_THRESHOLD_CONTINUOUS
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.otherEndActualBackwardArrival
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (x : H.outside) : ℝ :=
  sInf {t : ℝ | ∃ q ∈ B, Chronological H.g H.timeDirection (H.flow.eval (-t) q.val) x.val}

theorem ClassificationInput.other_end_actual_past_causal_sphere_arrival_joint_closed
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (hB : IsCompact B) :
    let φ := stationaryRestriction H.flow H.outside H.outside_stationary
    IsClosed {z : ℝ × H.outside | ∃ q ∈ B,
      CausalIn H.g H.timeDirection H.outside (φ (-z.1) q) z.2} := by
  dsimp only
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let _ : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB
  let F : ℝ × H.outside → H.outside := fun z => φ z.1 z.2
  have hF : Continuous F := continuous_snd.comp H.actualOrbitActionMap_continuous
  let map : ((ℝ × H.outside) × ↥B) → H.outside × H.outside :=
    fun z => (F (-z.1.1,z.2),z.1.2)
  have hMap : Continuous map :=
    (hF.comp ((continuous_fst.comp continuous_fst).neg.prodMk
        (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_fst)
  have hClosed := H.actualRelativeCausal_closedGraph.preimage hMap
  have h := other_end_causal_front_closed_over_original_compact_sphere
    (fun (z : ℝ × H.outside) (q : ↥B) => CausalIn H.g H.timeDirection H.outside (φ (-z.1) q) z.2) hClosed
  convert h using 1
  ext z
  constructor
  · rintro ⟨q,hq,hC⟩
    exact ⟨⟨q,hq⟩,hC⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,q.2,hq⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.otherEndActualBackwardArrival
#print axioms EMClassification.ClassificationInput.other_end_actual_past_causal_sphere_arrival_joint_closed