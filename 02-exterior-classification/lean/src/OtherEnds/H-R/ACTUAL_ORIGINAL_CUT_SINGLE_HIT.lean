import RAY_ACTUAL_ADMISSION_READBACK
import DOC_ACTUAL_CUT_NO_CHRONOLOGY
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)}

/-- Each original null generator hits the original acausal initial cut
at most once. The two flight lengths may differ and the endpoints need
not initially be equal. -/
theorem FlightIn.other_end_actual_flight_same_cut_duration
    {p q : M} {k l : SpaceTimeModel} {s t : ℝ} {v : M × SpaceTimeModel}
    (hf : H.FlightIn H.outside t (p,k) v) (hg : H.FlightIn H.outside s (q,l) v)
    (hp : p ∈ range H.cut.inclusion) (hq : q ∈ range H.cut.inclusion)
    (he : H.flightEnergy v = 0) (hv : H.flightDirection v < 0) :
    s = t := by
  let _ : T2Space M := H.hausdorff
  have step {P Q : M} {K L : SpaceTimeModel} {a b : ℝ}
      (hA : H.FlightIn H.outside a (P,K) v) (hB : H.FlightIn H.outside b (Q,L) v)
      (hP : P ∈ range H.cut.inclusion) (hQ : Q ∈ range H.cut.inclusion) : ¬ b < a := by
    intro hn
    obtain ⟨ha,c,h₀,h₁,hc,hD⟩ := hA
    have hb := hB.1
    have hq : a-b ∈ Icc (0:ℝ) a := ⟨sub_nonneg.mpr hn.le,sub_le_self _ hb⟩
    have hSuf := (subFlightIn_suffix hc hD hq).forget
    rw [sub_sub_cancel,h₁] at hSuf
    have hPoint : (c (a-b)).1 = Q := congrArg Prod.fst (hSuf.left hB.forget)
    have hStart : (c 0).1 = P := congrArg Prod.fst h₀
    have hF := future_null_on_flight hc ha (show H.flightEnergy (c a) = 0 by rwa [h₁])
      (show H.flightDirection (c a) < 0 by rwa [h₁])
    have hPiece := geodesic_piece_of_subinterval hc hD hF (left_mem_Icc.mpr ha) hq
      (sub_pos.mpr hn)
    have hne := actualRelativeCausalPiece_endpoint_ne H.g H.timeDirection H.outside
      H.globally_hyperbolic.1 hPiece
    have hAmb := actualRelativeCausal_to_ambient H.g H.timeDirection H.outside
      (Relation.ReflTransGen.single hPiece)
    have hEqual := H.cut.acausal (c 0).1 (hStart.symm ▸ hP) (c (a-b)).1 (hPoint.symm ▸ hQ) hAmb
    exact hne (Subtype.ext hEqual)
  exact le_antisymm (le_of_not_gt (step hg hf hq hp)) (le_of_not_gt (step hf hg hp hq))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.FlightIn.other_end_actual_flight_same_cut_duration