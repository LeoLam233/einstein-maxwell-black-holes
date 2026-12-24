import RAY_ACTUAL_FLIGHT_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Maximal backward phase domain from the given actual terminal phase.
There is no choice of local charts, geodesic completeness assumption,
or restricted set of finite chart chains in its definition. -/
def pastFlightDomain : Set (ℝ × (M × SpaceTimeModel)) :=
  {a | ∃ u, H.Flight a.1 u a.2}

open Classical in
def pastPhase (a : ℝ × (M × SpaceTimeModel)) : M × SpaceTimeModel :=
  if ha : a ∈ H.pastFlightDomain then Classical.choose ha else a.2

variable {H} {a : ℝ × (M × SpaceTimeModel)}

theorem pastPhase_flight (ha : a ∈ H.pastFlightDomain) :
    H.Flight a.1 (H.pastPhase a) a.2 := by
  unfold pastPhase
  rw [dite_eq_left ha]
  exact Classical.choose_spec ha

theorem pastPhase_eq {u : M × SpaceTimeModel} (hu : H.Flight a.1 u a.2) :
    H.pastPhase a = u :=
  (pastPhase_flight (H:=H) (a:=a) ⟨u,hu⟩).left hu

theorem pastFlightDomain_downward (ha : a ∈ H.pastFlightDomain) {t : ℝ}
    (h₀ : 0 ≤ t) (ht : t ≤ a.1) : (t,a.2) ∈ H.pastFlightDomain := by
  have h := pastPhase_flight ha
  obtain ⟨u,_,hu⟩ := h.split (t:=a.1-t) ⟨sub_nonneg.mpr ht,sub_le_self _ h₀⟩
  rw [sub_sub_cancel] at hu
  exact ⟨u,hu⟩

theorem pastPhase_composition {r s : ℝ} {v : M × SpaceTimeModel}
    (hs : (s,v) ∈ H.pastFlightDomain)
    (hr : (r,H.pastPhase (s,v)) ∈ H.pastFlightDomain) :
    (r+s,v) ∈ H.pastFlightDomain ∧
      H.pastPhase (r+s,v) = H.pastPhase (r,H.pastPhase (s,v)) := by
  have h := (pastPhase_flight hr).comp (pastPhase_flight hs)
  exact ⟨⟨_,h⟩,pastPhase_eq h⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.pastPhase_flight
#print axioms EMClassification.ClassificationInput.pastPhase_eq
#print axioms EMClassification.ClassificationInput.pastFlightDomain_downward
#print axioms EMClassification.ClassificationInput.pastPhase_composition

