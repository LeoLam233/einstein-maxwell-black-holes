import TOD6_ACTUAL_HORIZON_CLOSED_STATIONARY_GERM
import TOD6_ACTUAL_HORIZON_BOX_FRONTIER_GRAPH_R3
import DOC_SWEEP_PHYSICAL_SLOTS_R2

open Set Function Metric Filter
open scoped Manifold ContDiff Topology
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

/-- The true stationary vector is tangent at the center of the same
ordinary horizon box. Here the derivative is taken along the actual
flow inside the same chronological frontier, not by a coordinate ansatz. -/
theorem actual_horizon_center_stationary_tangent
    (D : H.ActualHorizonGraphBox p V) (hp : p ∈ H.HplusClosed)
    (hb : DifferentiableAt ℝ (horizonActualGraphDefining D.b) 0) :
    let e := extChartAt STModel p
    let K := mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e p (H.T p)
    fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm K) = 0 := by
  let e := extChartAt STModel p
  let c : ℝ → M := fun t => H.flow.eval t p
  let w : ℝ → SpaceTimeModel := fun t => D.L.symm (e (c t)-e p)
  let r := horizonActualGraphDefining D.b
  have c0 : c 0 = p := H.flow.zero p
  have hc : MDifferentiableAt RModel STModel c 0 :=
    (H.complete_generator p).1.contMDiffAt.mdifferentiableAt (by simp)
  have hSource : c 0 ∈ e.source := by rw [c0]; exact mem_extChartAt_source p
  have hChart : MDifferentiableAt STModel 𝓘(ℝ,SpaceTimeModel) e (c 0) := by
    apply mdifferentiableAt_extChartAt
    change c 0 ∈ (extChartAt STModel p).source at hSource
    simpa only [extChartAt_source] using hSource
  have hE : DifferentiableAt ℝ (e ∘ c) 0 := (hChart.comp 0 hc).differentiableAt
  have hK := actualChartVelocity_eq_fderiv p c 0 hc hSource
  change mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (c 0) (velocity c 0) =
    fderiv ℝ (e ∘ c) 0 1 at hK
  have hVel : velocity c 0 = H.T (c 0) := (H.complete_generator p).2 0
  rw [hVel,c0] at hK
  have hw₀ : w 0 = 0 := by simp [w,c0]
  have hd : HasDerivAt w (D.L.symm (fderiv ℝ (e ∘ c) 0 1)) 0 := by
    have hEd : HasDerivAt (e ∘ c) (fderiv ℝ (e ∘ c) 0 1) 0 :=
      hE.hasDerivAt
    exact D.L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hEd.sub_const (e p))
  have hb' : DifferentiableAt ℝ r (w 0) := by rwa [hw₀]
  have hW : ∀ᶠ t in 𝓝 (0:ℝ), w t ∈ ball (0:SpaceTimeModel) D.R :=
    hd.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (by rw [hw₀]; exact mem_ball_self D.radius_pos))
  have hS : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ e.source :=
    hc.continuousAt.tendsto.eventually ((isOpen_extChartAt_source p).mem_nhds hSource)
  have hEq : (fun t => r (w t)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [hW,hS] with t ht hs
    let J := fluxBoxFrame 1 (by norm_num)
    let u := J.symm (w t)
    have hu : J u = w t := J.apply_symm_apply _
    have hRead := D.actual_box_horizon_frontier_exact_graph u (show J u ∈ ball _ _ by rwa [hu])
    have hz : e.symm (e p+D.L (J u)) = c t := by
      rw [hu]
      change e.symm (e p+D.L (D.L.symm (e (c t)-e p))) = c t
      rw [D.L.apply_symm_apply,add_comm (e p),sub_add_cancel,e.left_inv hs]
    change e.symm (e p+D.L (J u)) ∈ H.HplusClosed ↔ u.1 = D.b u.2 at hRead
    rw [hz] at hRead
    have hU := hRead.mp (H.actual_Hplus_closed_stationary t hp)
    have hCoords := nullArea_fluxBoxFrame_one_coords u.1 u.2
    change (J u) 0 = u.1 ∧ nullAreaGraphProjection (J u) = u.2 at hCoords
    rw [hu] at hCoords
    change w t 0 - D.b (nullAreaGraphProjection (w t)) = 0
    rw [hCoords.1,hCoords.2,hU,sub_self]
  have hD := hb'.hasFDerivAt.comp_hasDerivAt 0 hd
  have hZero : HasDerivAt (fun t => r (w t)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hEq
  have he := hD.unique hZero
  rw [hw₀,← hK] at he
  exact he

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_horizon_center_stationary_tangent