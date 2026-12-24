import TOD6_OTHER_END_ACTUAL_NATIVE_KID_SKEW_MATRIX_LIMIT_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_METRIC_BOTH_LIMITS_ANY_FILTER_R2
import TOD6_OTHER_END_ACTUAL_RAISED_TIME_ROW_SAME_LIMIT_R8
import TOD6_OTHER_END_ACTUAL_NATIVE_SKEW_UNIFORM_VALUES_AND_DERIVATIVE_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Both actual signed spatial fields entering the original inward
pressure assertion converge on the whole far end, not just on each ray. -/
theorem OriginalKIDEndContext.other_end_actual_native_raised_time_row_whole_far_limit
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) :
    ∃ U : SpaceModel,
      Tendsto (fun x => WithLp.toLp 2 (fun i : Ix3 =>
        otherEndNativeRaisedTimeRow s dual i (Q.actualOtherEndNativeFrameMetric x,
          Q.actualOtherEndNativeKillingSkewMatrix x)))
        (comap (fun x : SpaceModel => ‖x‖) atTop) (𝓝 U) := by
  let l := comap (fun x : SpaceModel => ‖x‖) atTop
  have hX : Tendsto (fun x : SpaceModel => ‖x‖) l atTop :=
    tendsto_comap_iff.mp (tendsto_id : Tendsto id l l)
  obtain ⟨hG,hI⟩ := Q.actual_other_end_both_native_metric_limits_on_filter l id hX
  obtain ⟨R,_,C,_,A,hRate⟩ := Q.other_end_actual_native_skew_uniform_values_and_derivative
  have hAll := other_end_actual_uniform_radial_price_to_tendsto
    Q.normOriginalKIDSkewVec A Q.selectedEnd.exponent C (R+1) Q.selectedEnd.af.1
    (fun y hy => (hRate y ((lt_add_of_pos_right R zero_lt_one).trans hy)).2.2.1)
  have hF (i j : Ix4) : Tendsto (fun x => Q.actualOtherEndNativeKillingSkewMatrix x i j)
      l (𝓝 (A (i,j))) := ((continuous_apply (i,j)).tendsto A).comp hAll
  exact ⟨_,other_end_actual_raised_time_row_has_same_native_limit l
    Q.actualOtherEndNativeFrameMetric Q.actualOtherEndNativeKillingSkewMatrix
    Tod4.ηLorentzFour (fun i j => A (i,j)) s dual hG hI hF⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_raised_time_row_whole_far_limit