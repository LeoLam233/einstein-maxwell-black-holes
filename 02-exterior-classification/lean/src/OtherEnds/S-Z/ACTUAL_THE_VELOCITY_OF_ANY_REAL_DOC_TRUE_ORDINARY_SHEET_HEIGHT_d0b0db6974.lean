import TOD6_OTHER_END_ACTUAL_THE_SIGNED_ORDINARY_SHEET_DEFINING_FUNCTION_VANISHES_ON_THE_ACTUAL_DOC_FRONTIER_GERM_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- A true curve of old boundary points, not a postulated coordinate
orbit, pays the tangent equation for the null generator at its initial
event. The interposed chart is exactly the actual native chart at p. -/
theorem ClassificationInput.other_end_actual_vector_of_an_original_frontier_orbit_is_tangent_in_each_differentiable_ordinary_room
    (H : ClassificationInput (M:=M) (S:=S)) (p:M) (k:TVec p)
    (γ:ℝ→M) (h0:γ 0=p) (hc:ContinuousAt γ 0) (hFr:∀ᶠ s in 𝓝 (0:ℝ), γ s∈frontier H.outside)
    (hVel:HasDerivAt (fun s => (extChartAt STModel p) (γ s)) (chartForward p p k) 0)
    {V:Set M} (D:H.ActualHorizonGraphBox p V) (hD:DifferentiableAt ℝ (horizonActualGraphDefining D.b) 0) :
    fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm (chartForward p p k))=0 := by
  let e := extChartAt STModel p
  let o := e p
  let Y := fun s:ℝ => D.L.symm (e (γ s)-o)
  let f := horizonActualGraphDefining D.b
  have hY0 : Y 0=0 := by simp only [Y,h0,o,sub_self,map_zero]
  have hL := hVel.sub_const o
  have hE := D.L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hL
  have hY : HasDerivAt Y (D.L.symm (chartForward p p k)) 0 := hE
  have hd := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hY0.symm
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := h0 ▸ hc.tendsto
  have hG := ht.eventually (H.other_end_actual_true_DOC_frontier_reads_as_zero_on_every_original_ordinary_graph_near_its_center D)
  have hEq : (fun s => f (Y s)) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := by
    filter_upwards [hG,hFr] with s hs hf
    exact hs hf
  have hEq' := hEq.deriv_eq
  have hder : deriv (fun s => f (Y s)) 0 = fderiv ℝ f 0 (D.L.symm (chartForward p p k)) := hd.deriv
  exact hder.symm.trans (hEq'.trans (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_vector_of_an_original_frontier_orbit_is_tangent_in_each_differentiable_ordinary_room
