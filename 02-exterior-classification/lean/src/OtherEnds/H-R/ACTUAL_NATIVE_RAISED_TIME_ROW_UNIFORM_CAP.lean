import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_WHOLE_LIMIT_R9
import TOD6_OTHER_END_ACTUAL_NATIVE_RAISED_TIME_ROW_FIRST_PRICE_R8
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original raised signed time row is ultimately in any prescribed
Euclidean cap about its single physical limit, simultaneously over all
coordinates in the same marked end. -/
theorem OriginalKIDEndContext.other_end_actual_native_raised_time_row_uniform_cap
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) :
    let U := fun x => WithLp.toLp 2 (fun i : Ix3 =>
      otherEndNativeRaisedTimeRow s dual i
        (Q.actualOtherEndNativeFrameMetric x,Q.actualOtherEndNativeKillingSkewMatrix x))
    ∃ U₀ : SpaceModel, ∀ ε > 0, ∃ R : ℝ, ∀ x : SpaceModel, R < ‖x‖ →
      ‖U x-U₀‖ ≤ ε := by
  intro U
  obtain ⟨U₀,hU⟩ := Q.other_end_actual_native_raised_time_row_whole_far_limit s dual
  refine ⟨U₀,?_⟩
  intro ε hε
  have hN : ∀ᶠ x in comap (fun y : SpaceModel => ‖y‖) atTop, U x ∈ ball U₀ ε :=
    hU (ball_mem_nhds U₀ hε)
  rw [Filter.eventually_comap] at hN
  obtain ⟨R,hR⟩ := eventually_atTop.mp hN
  exact ⟨R,fun x hx => (show dist (U x) U₀ < ε from hR ‖x‖ hx.le x rfl).le⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_raised_time_row_uniform_cap
