import RAY_ACTUAL_REVERSE_TIME_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)

def reverseDomain : Set (ℝ × GeodesicState) :=
  {u | 0 < u.1 ∧ geodesicStateScale (-u.1) u.2 ∈ A.domain}

theorem reverseDomain_open : IsOpen (reverseDomain A) := by
  have hc : Continuous (fun u : ℝ × GeodesicState => geodesicStateScale (-u.1) u.2) := by
    change Continuous (fun u : ℝ × GeodesicState => (u.2.1, (-u.1) • u.2.2))
    exact (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.neg.smul (continuous_snd.comp continuous_snd))
  exact ((isOpen_lt continuous_const continuous_fst).inter (A.domain_open.preimage hc))

theorem reverseAt_flight {q : ℝ × GeodesicState} (hq : q ∈ reverseDomain A)
    (hO : O ⊆ (extChartAt STModel p).target) :
    H.Flight q.1 (phaseOut p (A.reverseAt q)) (phaseOut p q.2) := by
  obtain ⟨c,hc,h₀,h₁⟩ := A.reverseAt_arc hq.1 hq.2
  refine ⟨hq.1.le,phaseOut p ∘ c,congrArg (phaseOut p) h₀,congrArg (phaseOut p) h₁,?_⟩
  intro t ht
  exact geoAt_out (hO (hc t ht).1) (hc t ht).2

theorem reverseAt_eq_of_flight {q : ℝ × GeodesicState} {u : M × SpaceTimeModel}
    (hq : q ∈ reverseDomain A) (hO : O ⊆ (extChartAt STModel p).target)
    (hf : H.Flight q.1 u (phaseOut p q.2)) :
    phaseOut p (A.reverseAt q) = u :=
  (reverseAt_flight A hq hO).left hf

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.reverseDomain_open
#print axioms EMClassification.ClassificationInput.reverseAt_flight
#print axioms EMClassification.ClassificationInput.reverseAt_eq_of_flight

