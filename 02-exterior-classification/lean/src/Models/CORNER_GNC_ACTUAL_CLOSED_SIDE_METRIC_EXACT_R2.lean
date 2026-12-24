import TOD2_CORNER_GNC_ACTUAL_CLOSED_SIDE_CONNECTION_FROM_TRUE_PULL_R3

/-! Continuity on the genuine affine side makes the original
positive-side pullback determine the metric exactly on the launch
axis as well. This does not identify the arbitrary smooth thickenings. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem gnc_actual_closed_side_reads_same_open_metric_pair
    (G F:Cov2) (f:E→E) (Q:Set E) (x:E)
    (X:x∈closure Q) (C:ContDiffAt ℝ (1+1) f x)
    (g:MetricConnectionAt G x) (h:MetricConnectionAt F (f x))
    (onSide:∀z∈Q,∀u v,immersionMetric F f z u v=chartB G z u v) (u v:E) :
    immersionMetric F f x u v=chartB G x u v := by
  have D : ContinuousAt (fderiv ℝ f) x := (C.fderiv_right (m:=1) (by norm_num)).continuousAt
  have U : ContinuousAt (fun z=>fderiv ℝ f z u) x := D.clm_apply continuousAt_const
  have V : ContinuousAt (fun z=>fderiv ℝ f z v) x := D.clm_apply continuousAt_const
  have K : ContinuousAt (fun z=>chartB F (f z)) x := h.B.continuousAt.comp C.continuousAt
  have L : ContinuousAt (fun z=>immersionMetric F f z u v) x := (K.clm_apply U).clm_apply V
  have R : ContinuousAt (fun z=>chartB G z u v) x :=
    (g.B.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have H : (fun z=>immersionMetric F f z u v)=ᶠ[𝓝[Q] x] (fun z=>chartB G z u v) :=
    (show ∀ᶠ z in 𝓝[Q] x,z∈Q from self_mem_nhdsWithin).mono (fun z hz=>onSide z hz u v)
  have : NeBot (𝓝[Q] x) := mem_closure_iff_nhdsWithin_neBot.mp X
  exact tendsto_nhds_unique L.continuousWithinAt (R.continuousWithinAt.congr' H.symm)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_closed_side_reads_same_open_metric_pair
