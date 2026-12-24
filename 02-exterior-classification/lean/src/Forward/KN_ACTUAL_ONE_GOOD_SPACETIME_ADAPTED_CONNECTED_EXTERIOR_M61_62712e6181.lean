import integration_tod3.RecoveryActualGloballyFixedEqualityBranch

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 PairedGeometry SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {B:Type*} [TopologicalSpace B]

theorem kn_actual_one_zero_differential_in_any_single_physical_chart_per_original_point_gives_one_constant_on_the_entire_connected_open_side
    (A:ActualSpatialMetricAtlas B) (W:Set B) (wo:IsOpen W) (wp:IsPreconnected W) (a:B→ℝ)
    (localRead:∀x∈W,∃i:B,x∈(A.chart i).source ∧ HasFDerivAt (a∘(A.chart i).symm) (0:SpaceModel→L[ℝ]ℝ) (A.chart i x)):
    ∀x∈W,∀y∈W,a x=a y:=by
  apply actual_written_zero_derivative_is_one_constant_on_connected_original_side A W wo wp a
  intro q y hy
  let e:=A.chart q
  let x:=e.symm y
  have qx:x∈e.source:=e.map_target hy.1
  have ey:e x=y:=e.right_inv hy.1
  obtain ⟨i,ix,d⟩:=localRead x hy.2
  let j:=A.chart i
  let T:=A.transition q i
  have move:T y=j x:=by rw [←ey];exact A.transition_reads qx
  have td:DifferentiableAt ℝ T y:=ey ▸ A.transitionDiff q i x ⟨qx,ix⟩
  have dc:HasFDerivAt (a∘j.symm) (0:SpaceModel→L[ℝ]ℝ) (T y):=move.symm ▸ d
  have comp:=dc.comp y td.hasFDerivAt
  have src:Tendsto e.symm (𝓝 y) (𝓝 x):=e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy.1)
  have eq:(a∘e.symm)=ᶠ[𝓝 y]((a∘j.symm)∘T):=(src.eventually (j.open_source.mem_nhds ix)).mono (fun v hv=>by
    change a (e.symm v)=a (j.symm (j (e.symm v)))
    rw [j.left_inv hv])
  exact (show HasFDerivAt ((a∘j.symm)∘T) (0:SpaceModel→L[ℝ]ℝ) y by simpa using comp).congr_of_eventuallyEq eq

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_zero_differential_in_any_single_physical_chart_per_original_point_gives_one_constant_on_the_entire_connected_open_side
