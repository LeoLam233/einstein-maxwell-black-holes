import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_TIME_ORIENTATION_PAIRS_CONTINUOUSLY_AND_NONTRIVIALLY_WITH_EVERY_INTRINSIC_NONZERO_NULL_VECTOR_ON_ITS_OWN_TRUE_LABEL_CARRIER_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_LINE_BARRIER_COMMUNICATION
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_native_stationary_curve_in_any_actual_spacetime_chart_has_its_true_physical_Killing_velocity_at_every_time_inside_that_chart
    (H:ClassificationInput (M:=M) (S:=S)) (j p:M) (t:ℝ)
    (room:H.flow.eval t p∈(extChartAt STModel j).source):
    HasDerivAt (fun s:ℝ=>extChartAt STModel j (H.flow.eval s p))
      (chartForward j (H.flow.eval t p) (H.T (H.flow.eval t p))) t:=by
  let c:=fun s:ℝ=>H.flow.eval s p
  let e:=extChartAt STModel j
  obtain ⟨smooth,gen⟩:=H.complete_generator p
  have mc:MDifferentiableAt RModel STModel c t:=smooth.contMDiffAt.mdifferentiableAt (by simp)
  have me:MDifferentiableAt STModel STModel e (c t):=mdifferentiableAt_extChartAt (I:=STModel) (x:=j) (by simpa only [extChartAt_source] using room)
  have de:DifferentiableAt ℝ (e ∘ c) t:=mdifferentiableAt_iff_differentiableAt.mp (me.comp t mc)
  have dr:fderiv ℝ (e ∘ c) t (1:ℝ)=chartForward j (c t) (velocity c t):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp t me mc]
    rfl
  have cl:HasDerivAt (e ∘ c) (chartForward j (c t) (velocity c t)) t:=dr ▸ de.hasFDerivAt.hasDerivAt
  have value:velocity c t=H.T (c t):=gen t
  rw [value] at cl
  exact cl
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_native_stationary_curve_in_any_actual_spacetime_chart_has_its_true_physical_Killing_velocity_at_every_time_inside_that_chart
