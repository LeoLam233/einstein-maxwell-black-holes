import TOD6_OTHER_END_ACTUAL_FAR_CARTESIAN_PLANES_CLOSED_IN_COMPONENT_R2
import TOD6_OTHER_END_ACTUAL_RETURN_ARRIVALS_POSITIVE_CUT
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Every nonempty true far Cartesian plane of the other marked
cut obtains an actual minimizer of the sum of the two original
arrival times on that very plane. -/
theorem ClassificationInput.other_end_actual_far_plane_return_time_attains_same_minimum
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior)
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (hCut : B ⊆ H.cutInExterior)
    (L : SpaceModel →L[ℝ] ℝ) (d : ℝ)
    (hSphere : ∀ y : SpaceModel, E.R₀ < ‖y‖ →
      (∃ q ∈ B, q.val = E.ι y) → |L y| ≤ d) :
    ∃ R > E.R₀, ∀ c : ℝ, max (‖L‖ * R) d < |c| →
      let K := {p : H.outside | p ∈ H.cutComponent x₀ ∧
        ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ E.ι y = p.val ∧ L y = c}
      K.Nonempty → ∃ p ∈ K, ∀ q ∈ K,
        H.otherEndActualForwardArrival B p + H.otherEndActualBackwardArrival B p ≤
        H.otherEndActualForwardArrival B q + H.otherEndActualBackwardArrival B q := by
  obtain ⟨R,hR,hClosed⟩ := H.other_end_actual_far_cartesian_planes_are_closed_in_same_cut_component
    E x₀ hx₀ L
  refine ⟨R,hR,?_⟩
  intro c hc K hK
  have hKa : IsClosed K := hClosed c ((le_max_left _ _).trans_lt hc)
  have hPos : ∀ p ∈ K, 0 ≤ H.otherEndActualForwardArrival B p ∧ 0 ≤ H.otherEndActualBackwardArrival B p := by
    rintro p ⟨hp,y,hy,hEq,hL⟩
    have hpC : p ∈ H.cutInExterior := connectedComponentIn_subset _ _ hp
    have hpB : p ∉ B := by
      intro h
      have ta := hSphere y hy ⟨p,h,hEq.symm⟩
      rw [hL] at ta
      exact (not_lt_of_ge ta) ((le_max_right _ _).trans_lt hc)
    obtain ⟨a,b⟩ := H.other_end_return_arrivals_positive_on_original_cut_off_source_sphere
      x hx B hB hne hTail hCut p hpC hpB
    exact ⟨a.le,b.le⟩
  exact other_end_actual_return_sum_has_minimum_on_closed_section
    (H.otherEndActualForwardArrival B) (H.otherEndActualBackwardArrival B)
    (H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB hne hTail).1
    (H.other_end_actual_backward_arrival_continuous_and_attained x hx B hB hne hTail).1
    K hKa hK hPos (H.other_end_actual_double_arrival_window_compact x hx B hB hne hTail)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_plane_return_time_attains_same_minimum


