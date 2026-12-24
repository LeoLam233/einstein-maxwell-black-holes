import TOD6_ACTUAL_HORIZON_BOX_FRONTIER_GRAPH_R3
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- The ambient coordinates of *any* point of the real original sheet
in the fixed interior graph room are recovered from their actual spatial
projection. This applies to moving centers, not just to the box origin. -/
theorem other_end_actual_native_graph_recovery_at_every_ordinary_sheet_point_in_the_same_room
    (D:H.ActualHorizonGraphBox p V) (q:M) (hq:q∈(extChartAt STModel p).source)
    (hH:q∈H.HplusClosed) :
    let e := extChartAt STModel p
    let u := D.L.symm (e q-e p)
    u∈ball (0:SpaceTimeModel) D.R →
      fluxBoxFrame 1 (by norm_num) (D.b (nullAreaGraphProjection u),nullAreaGraphProjection u)=u ∧
      horizonActualGraphDefining D.b u=0 := by
  dsimp only
  let e := extChartAt STModel p
  let o := e p
  let u := D.L.symm (e q-o)
  let J := fluxBoxFrame 1 (by norm_num)
  have hJ : J (u 0,nullAreaGraphProjection u)=u := nullAreaSpaceTime_vertical_base u
  have hEq : e.symm (o+D.L u)=q := by
    change e.symm (o+D.L (D.L.symm (e q-o)))=q
    rw [D.L.apply_symm_apply,add_comm o,sub_add_cancel,e.left_inv hq]
  intro hu
  have hh : J (u 0,nullAreaGraphProjection u)∈ball (0:SpaceTimeModel) D.R := hJ.symm ▸ hu
  have hmem : e.symm (o+D.L (J (u 0,nullAreaGraphProjection u)))∈H.HplusClosed := by
    rw [hJ,hEq]
    exact hH
  have h := (D.actual_box_horizon_frontier_exact_graph (u 0,nullAreaGraphProjection u) hh).mp hmem
  change u 0=D.b (nullAreaGraphProjection u) at h
  refine ⟨?_,sub_eq_zero.mpr h⟩
  change J (D.b (nullAreaGraphProjection u),nullAreaGraphProjection u)=u
  rw [←h]
  exact hJ

/-- A moving orbit of original ordinary horizon points has velocity in this
same room's actual graph kernel.  The box may be centered at another point. -/
theorem other_end_actual_velocity_of_a_true_ordinary_horizon_orbit_is_in_the_same_noncentral_graph_kernel
    (D:H.ActualHorizonGraphBox p V) (q:M) (hq:q∈(extChartAt STModel p).source)
    (k:TVec q) (γ:ℝ→M) (h0:γ 0=q) (hc:ContinuousAt γ 0)
    (hH:∀ᶠ t in 𝓝 (0:ℝ), γ t∈H.HplusClosed)
    (hVel:HasDerivAt (fun s => (extChartAt STModel p) (γ s)) (chartForward p q k) 0) :
    let e := extChartAt STModel p
    let u := D.L.symm (e q-e p)
    u∈ball (0:SpaceTimeModel) D.R → DifferentiableAt ℝ (horizonActualGraphDefining D.b) u →
      fderiv ℝ (horizonActualGraphDefining D.b) u (D.L.symm (chartForward p q k))=0 := by
  dsimp only
  let e := extChartAt STModel p
  let o := e p
  let u := D.L.symm (e q-o)
  let Y := fun s:ℝ => D.L.symm (e (γ s)-o)
  let f := horizonActualGraphDefining D.b
  intro hu hDiff
  have hY0 : Y 0=u := by change D.L.symm (e (γ 0)-o)=_; rw [h0]
  have hY : HasDerivAt Y (D.L.symm (chartForward p q k)) 0 :=
    D.L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hVel.sub_const o)
  have hComp := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hY0.symm
  have hb : ∀ᶠ s in 𝓝 (0:ℝ), Y s∈ball (0:SpaceTimeModel) D.R :=
    hY.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hY0.symm ▸ hu))
  have ht : Tendsto γ (𝓝 0) (𝓝 q) := h0 ▸ hc.tendsto
  have hSrc := ht.eventually ((isOpen_extChartAt_source p).mem_nhds hq)
  have hz : (fun s => f (Y s))=ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := by
    filter_upwards [hSrc,hH,hb] with s hs hh hB
    exact (D.other_end_actual_native_graph_recovery_at_every_ordinary_sheet_point_in_the_same_room
      (γ s) hs hh hB).2
  have hd : deriv (fun s => f (Y s)) 0 = fderiv ℝ f u (D.L.symm (chartForward p q k)) := hComp.deriv
  exact hd.symm.trans (hz.deriv_eq.trans (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv)

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_native_graph_recovery_at_every_ordinary_sheet_point_in_the_same_room
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_velocity_of_a_true_ordinary_horizon_orbit_is_in_the_same_noncentral_graph_kernel
