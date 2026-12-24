import TOD6_OTHER_END_ACTUAL_UNIT_NORMAL_LARGE_CARTESIAN_COMPONENT
import TOD6_OTHER_END_ACTUAL_PHYSICAL_UNIT_DIRECTIONS_EUCLIDEAN_NORM_LIMIT
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Uniform lower Euclidean speed for every physical unit tangent in
the same marked tail; the point and direction can change simultaneously. -/
theorem ClassificationInput.other_end_actual_all_far_physical_unit_tangents_have_euclidean_square_at_least_three_quarters
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ r : ℝ, ∀ x : SpaceModel, r < ‖x‖ → ∀ v : SpaceModel,
      H.g (E.ι x) (mfderiv CutModel STModel E.ι x v) (mfderiv CutModel STModel E.ι x v)=1 →
      3/4 ≤ ‖v‖^2 := by
  classical
  by_contra! h
  have hN (n : ℕ) := h (n:ℝ)
  choose x hx v hv hSmall using hN
  have hRad : Tendsto (fun n => ‖x n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hx n).le) tendsto_natCast_atTop_atTop
  have hNorm := H.other_end_actual_physical_unit_directions_have_euclidean_unit_limit E x v hRad
    (Filter.Eventually.of_forall hv)
  have hSq := hNorm.pow 2
  have hh : ∀ᶠ n : ℕ in atTop, 3/4 < ‖v n‖^2 :=
    hSq.eventually (Ioi_mem_nhds (by norm_num : (3/4:ℝ)<1^2))
  obtain ⟨n,hn⟩ := hh.exists
  exact (not_lt_of_ge hn.le) (hSmall n)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_far_physical_unit_tangents_have_euclidean_square_at_least_three_quarters
