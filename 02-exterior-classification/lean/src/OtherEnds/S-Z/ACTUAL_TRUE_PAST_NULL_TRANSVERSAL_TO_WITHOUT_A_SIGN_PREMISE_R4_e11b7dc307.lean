import TOD6_OTHER_END_ACTUAL_THE_CANONICAL_EXPONENT_OF_A_MOVING_OLD_HORIZON_PHASE_HAS_THE_SAME_AFFINE_GRAPH_RADIAL_VELOCITY_R4
import TOD6_OTHER_END_ACTUAL_THE_NONPOSITIVE_SIGNED_SIDE_CONTAINS_THE_TRUE_DOC_CLOSURE_IN_EACH_ORDINARY_CHART
import TOD6_OTHER_END_ACTUAL_THE_TRUE_PAST_NULL_RAY_FROM_AN_ORDINARY_FUTURE_HORIZON_LIES_IN_THE_ACTUAL_DOC_CLOSURE_R2
import TOD6_OTHER_END_ACTUAL_A_NONVANISHING_RADIAL_JET_ENTERING_THE_CLOSED_SIGNED_SIDE_HAS_STRICTLY_NEGATIVE_DERIVATIVE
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


/-- The sign is not a choice of time normalization for the displayed
graph: the true past radial null segment lies in closure D, so only
the negative sign is possible once the genuine graph transversality
is nonzero. This works even if the compact parameter family has no
manifold structure. -/
theorem ClassificationInput.other_end_actual_non_tangent_physical_past_null_phase_at_the_genuine_ordinary_future_sheet_has_negative_height_derivative
    (H : ClassificationInput (M:=M) (S:=S)) (p:M) (hp:p∈H.HplusClosed)
    (hvis:p∈chronoFuture H.g H.timeDirection H.saturatedEnd) {V:Set M}
    (D:H.ActualHorizonGraphBox p V) (N:TVec p)
    (hn:H.g p N N=0) (hPast:0<H.g p N (H.timeDirection p))
    (hDiff:DifferentiableAt ℝ (horizonActualGraphDefining D.b) 0)
    (hTrans:fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm (chartForward p p N))≠0) :
    fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm (chartForward p p N))<0 := by
  let e := extChartAt STModel p
  let o := e p
  let F := horizonActualGraphDefining D.b
  let c := fun r:ℝ => H.actualExpBase (p,r • N)
  let b : Unit→M := fun _ => p
  let v : (u:Unit)→TVec (b u) := fun _ => N
  obtain ⟨Y,W,hY,hY0,_,hW0,hRep,hJet,_⟩ := H.other_end_actual_same_moving_ordinary_horizon_phases_have_a_genuine_affine_exponential_jet
    b v () continuousAt_const continuousAt_const D
  let a := fun r:ℝ => Y (r,())
  have hArg : ContinuousAt (fun r:ℝ => (r,())) 0 := continuousAt_id.prodMk continuousAt_const
  have ha : ContinuousAt a 0 := hY.comp (f:=fun r:ℝ => (r,())) hArg
  have ha0 : a 0=0 := hY0
  have hVel : HasDerivAt a (D.L.symm (chartForward p p N)) 0 := by
    have h := hJet.self_of_nhds
    rw [hW0] at h
    exact h
  have hD := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hVel ha0.symm
  have hF0 : F (a 0)=0 := by
    simp only [F,horizonActualGraphDefining,ha0,PiLp.zero_apply,map_zero,D.center,sub_zero]
  obtain ⟨ε,hε,hCl⟩ := H.other_end_actual_past_radial_nulls_from_the_ordinary_future_horizon_stay_in_the_true_DOC_closure p hp hvis N hn hPast
  have ht : Tendsto c (𝓝 0) (𝓝 p) := H.other_end_actual_canonical_exponential_along_every_physical_vector_tends_to_its_true_base p N
  have hSign := ht.eventually (H.other_end_actual_original_DOC_closure_has_nonpositive_affine_graph_height_in_the_same_ordinary_room D)
  have hRep' := hArg.tendsto.eventually hRep
  have hA : ContinuousAt (fun r:ℝ => o+D.L (a r)) 0 := continuousAt_const.add
    (D.L.continuous.continuousAt.comp ha)
  have hhTar : o+D.L (a 0)∈e.target := by rw [ha0,map_zero,add_zero]; exact e.map_source (mem_extChartAt_source p)
  have hTar := hA.preimage_mem_nhds ((isOpen_extChartAt_target p).mem_nhds hhTar)
  apply other_end_actual_nonzero_radial_derivative_is_strictly_negative_from_closed_one_sided_contact (fun r => F (a r)) _
    hD hF0 hTrans
  have hshort : Iio ε∈𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
  filter_upwards [hSign.filter_mono nhdsWithin_le_nhds,hRep'.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds hTar,hshort,self_mem_nhdsWithin] with r hs hr hw hsm hpos
  have hM := hs (hCl r ⟨hpos,le_of_lt hsm⟩)
  have hR : c r=e.symm (o+D.L (a r)) := hr
  have hEA : e (c r)=o+D.L (a r) := (congrArg e hR).trans (e.right_inv hw)
  change F (D.L.symm (e (c r)-o))≤0 at hM
  have hEA' : e (c r)-o=D.L (a r) := by rw [hEA]; abel
  simpa only [hEA',D.L.symm_apply_apply] using hM

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_non_tangent_physical_past_null_phase_at_the_genuine_ordinary_future_sheet_has_negative_height_derivative
