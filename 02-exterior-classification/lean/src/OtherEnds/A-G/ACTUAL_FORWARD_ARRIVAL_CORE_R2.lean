import TOD6_OTHER_END_ACTUAL_ARRIVAL_NONEMPTY_BDD
import TOD6_OTHER_END_ARRIVAL_ACTUAL_CHRONOLOGY_OPEN_UPWARD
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

def ClassificationInput.otherEndActualForwardArrival
    (H : ClassificationInput (M:=M) (S:=S)) (B : Set H.outside) (x : H.outside) : ℝ :=
  sInf {t : ℝ | ∃ q ∈ B, Chronological H.g H.timeDirection x.val (H.flow.eval t q.val)}

theorem ClassificationInput.other_end_actual_forward_arrival_continuous_and_attained
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R) :
    let φ := stationaryRestriction H.flow H.outside H.outside_stationary
    let a := H.otherEndActualForwardArrival B
    Continuous a ∧ ∀ t p,
      (a p < t ↔ ∃ q ∈ B, Chronological H.g H.timeDirection p.val (H.flow.eval t q.val)) ∧
      (a p ≤ t ↔ ∃ q ∈ B, CausalIn H.g H.timeDirection H.outside p (φ t q)) := by
  dsimp only
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let A := fun t : ℝ => {p : H.outside | ∃ q ∈ B, Chronological H.g H.timeDirection p.val (H.flow.eval t q.val)}
  let C := fun t : ℝ => {p : H.outside | ∃ q ∈ B, CausalIn H.g H.timeDirection H.outside p (φ t q)}
  let a := H.otherEndActualForwardArrival B
  have hJ := H.other_end_actual_causal_sphere_arrival_joint_closed B hB
  have hc (t : ℝ) : IsClosed (C t) :=
    hJ.preimage (continuous_const.prodMk continuous_id : Continuous fun p : H.outside => (t,p))
  have hCC (p : H.outside) : IsClosed {t : ℝ | p ∈ C t} :=
    hJ.preimage (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => (t,p))
  have forget {p q : H.outside} (h : CausalIn H.g H.timeDirection H.outside p q) :
      CausalReach H.g H.timeDirection p.val q.val := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih =>
        obtain ⟨c,h0,h1,_,hC,hDer⟩ := hStep
        exact ih.tail ⟨c,h0,h1,hC,hDer⟩
  have hCh (t : ℝ) (p : H.outside) : a p < t ↔ p ∈ A t := by
    obtain ⟨hN,hD⟩ := H.other_end_actual_chronological_sphere_arrivals_nonempty_bdd x hx B hB hne p
    exact other_end_open_upward_arrival_exact_infimum _ hN hD
      (H.other_end_actual_chronological_sphere_arrivals_open_in_time B p)
      (fun hs ht => H.other_end_actual_chronological_sphere_arrivals_upward B p hTail ht hs) t
  have hCa (t : ℝ) (p : H.outside) : a p ≤ t ↔ p ∈ C t := by
    obtain ⟨hN,hD⟩ := H.other_end_actual_chronological_sphere_arrivals_nonempty_bdd x hx B hB hne p
    refine other_end_causal_arrival_exact_threshold _ _ hN hD
      (H.other_end_actual_chronological_sphere_arrivals_open_in_time B p)
      (fun hs ht => H.other_end_actual_chronological_sphere_arrivals_upward B p hTail ht hs)
      ?_ (hCC p) ?_ t
    · rintro s ⟨q,hq,h⟩
      exact ⟨q,hq,H.outside_causal_of_chronological h⟩
    · intro s u h hsu
      obtain ⟨q,hq,hqC⟩ := h
      have hAbs := actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz H.timeDirection
        H.direction_continuous H.timelike_direction (forget hqC)
      exact ⟨q,hq,hAbs.2 _ (actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
        H.complete_generator q.val (H.futureGeneratorOnOriginalTailOrbit (hTail q hq)) hsu)⟩
  exact ⟨other_end_actual_arrival_continuous_from_both_thresholds A C a
    (H.other_end_actual_chronological_sphere_arrivals_open_in_point B) hc
    (fun t p => (hCh t p).symm) (fun t p => (hCa t p).symm),
    fun t p => ⟨hCh t p,hCa t p⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.otherEndActualForwardArrival
#print axioms EMClassification.ClassificationInput.other_end_actual_forward_arrival_continuous_and_attained