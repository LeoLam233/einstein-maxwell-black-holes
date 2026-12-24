import CAUSAL_ACTUAL_COVER_CHRONOLOGICAL_OPEN_R2
import CAUSAL_ACTUAL_COVER_FAR_SPHERE_INFIMUM_R2
import CAUSAL_ACTUAL_COVER_ZERO_ARRIVAL
import DOC_ACTUAL_COVER_ORBIT_ACTION_LAWS
import DOC_ACTUAL_FAR_SPHERE_LIFTS_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

/-- The feasible set records the two actual copies and is defined by
causal reach, not by its projection or by a closure predicate. -/
def actualCover_arrivals (A B : Set (actualPathClassCover x0)) : Set ℝ :=
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  {t | 0 ≤ t ∧ ∃ a ∈ A, ∃ b ∈ B, ActualCoverProjectedReach H.g H.timeDirection H.outside
    (actualPathClassProjection x0) a (H.actualCoverOrbitEval x0 t b)}

theorem actualCover_strict_time_open (a b : actualPathClassCover x0) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    IsOpen {t | ActualCoverProjectedChronological H.g H.timeDirection H.outside
      (actualPathClassProjection x0) a (H.actualCoverOrbitEval x0 t b)} := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  have h : Continuous (fun t : ℝ => (a,H.actualCoverOrbitEval x0 t b)) :=
    continuous_const.prodMk ((H.actualCoverOrbitEval_continuous x0).comp
      (continuous_id.prodMk continuous_const))
  exact (H.actualCover_chronological_open x0).preimage h

/-- At the *first causal* contact between different lifted copies
of a distant sphere, the time is positive and no pair of points on
the two copies is timelike-related at that time. -/
theorem actualCover_first_arrival {R : ℝ} (hR : H.R < R) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ∀ (A B : Set (actualPathClassCover x0)), IsCompact A → IsCompact B → Disjoint A B →
    (∀ p ∈ A ∪ B, (actualPathClassProjection x0 p).val ∈
      H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R}) →
    let F := H.actualCover_arrivals x0 A B
    F.Nonempty → IsLeast F (sInf F) ∧ 0 < sInf F ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ActualCoverProjectedChronological H.g H.timeDirection H.outside
        (actualPathClassProjection x0) a (H.actualCoverOrbitEval x0 (sInf F) b) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : T2Space M := H.hausdorff
  dsimp only
  intro A B hA hB hd hS hF
  let p := actualPathClassProjection x0
  let F := H.actualCover_arrivals x0 A B
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  have hmin : IsLeast F (sInf F) := by
    have hlow : BddBelow F := ⟨0,fun _ ht => ht.1⟩
    exact ⟨H.actualCover_farSphere_inf_attained x0 x hx R hR A B hA hB hS hF,
      fun _ ht => csInf_le hlow ht⟩
  have hpos : 0 < sInf F := by
    refine lt_of_le_of_ne hmin.1.1 ?_
    intro h0
    obtain ⟨a,ha,b,hb,hab⟩ := hmin.1.2
    rw [← h0,H.actualCoverOrbitEval_zero] at hab
    have hc := (H.actualFixedEndSphere_compact hR).2
    have he := actualCoverProjectedReach_eq_of_cut_membership H.g H.timeDirection H.outside
      (range H.cut.inclusion) H.globally_hyperbolic.1 H.cut.acausal p
      (a:=a) (b:=b) (hc (hS a (Or.inl ha))) (hc (hS b (Or.inr hb))) hab
    exact Set.disjoint_left.mp hd ha (he.symm ▸ hb)
  refine ⟨hmin,hpos,?_⟩
  intro a ha b hb hstrict
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    ((H.actualCover_strict_time_open x0 a b).mem_nhds (show sInf F ∈ _ from hstrict))
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hpos (sub_lt_self (sInf F) hδ))
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
  have htB : t ∈ Metric.ball (sInf F) δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr ht')]
    linarith only [(le_max_right _ _).trans_lt ht]
  have htF : t ∈ F := ⟨ht0.le,a,ha,b,hb,actualCoverProjectedChronological_toReach H.g
    H.timeDirection H.outside p (hball htB)⟩
  exact (not_lt_of_ge (hmin.2 htF)) ht'

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_strict_time_open
#print axioms EMClassification.ClassificationInput.actualCover_first_arrival
