import CAUSAL_ACTUAL_COVER_ATTAIN_COMPACT_DIAMOND
import DOC_ACTUAL_FIXED_SPHERE_CONNECTOR_WINDOW
import CAUSAL_ACTUAL_ARRIVAL_APPROXIMATING_SEQUENCE

open Set Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCover_farSphere_inf_attained
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ∀ (x : SpaceModel), H.R < ‖x‖ → ∀ (R : ℝ), H.R < R →
    ∀ (A B : Set (actualPathClassCover x0)), IsCompact A → IsCompact B →
    (∀ p ∈ A ∪ B, (actualPathClassProjection x0 p).val ∈
      H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R}) →
    let F : Set ℝ := {t | 0 ≤ t ∧ ∃ a ∈ A, ∃ b ∈ B,
      ActualCoverProjectedReach H.g H.timeDirection H.outside
        (actualPathClassProjection x0) a (H.actualCoverOrbitEval x0 t b)}
    F.Nonempty → sInf F ∈ F := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro x hx R hR A B hA hB hsphere
  let p := actualPathClassProjection x0
  let F : Set ℝ := {t | 0 ≤ t ∧ ∃ a ∈ A, ∃ b ∈ B,
    ActualCoverProjectedReach H.g H.timeDirection H.outside p a (H.actualCoverOrbitEval x0 t b)}
  change F.Nonempty → sInf F ∈ F
  rintro ⟨τ,hτ⟩
  obtain ⟨h0,t,ht,htlim⟩ := actualArrival_approximatingSequence F τ hτ (fun _ h => h.1)
  choose a ha b hb hab using fun n => (ht n).1.2
  let a' (n : ℕ) : A := ⟨a n,ha n⟩
  let b' (n : ℕ) : B := ⟨b n,hb n⟩
  obtain ⟨K,hK,hwin⟩ := H.actualFixedSphereConnectors_compactDiamond x hx hR (τ+1)
  have hdiamond (n : ℕ) (r : H.outside)
      (har : CausalIn H.g H.timeDirection H.outside (p (a' n).val) r)
      (hrb : CausalIn H.g H.timeDirection H.outside r
        (p (H.actualCoverOrbitEval x0 (t n) (b' n).val))) : r ∈ K := by
    unfold p at hrb
    rw [H.actualCoverOrbitEval_projection] at hrb
    exact hwin (p (a n)) (hsphere (a n) (Or.inl (ha n)))
      (p (b n)) (hsphere (b n) (Or.inr (hb n))) (t n) (ht n).2 r har hrb
  obtain ⟨a0,b0,h⟩ := H.actualCover_attain_of_compactDiamond x0 A B K hA hB hK
    a' b' t (sInf F) htlim hab hdiamond
  exact ⟨h0,a0.val,a0.property,b0.val,b0.property,h⟩

end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_farSphere_inf_attained
