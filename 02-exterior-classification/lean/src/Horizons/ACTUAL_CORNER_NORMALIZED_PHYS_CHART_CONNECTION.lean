import TOD6_HORIZON_ACTUAL_OLD_GRAPH_REPARAMETERIZATION_GERM
import TOD6_HORIZON_ACTUAL_TOTAL_GEODESIC_TRUE_REPARAM_R2
import TOD6_HORIZON_ACTUAL_CORNER_AFFINE_POSTCOMPOSE_JETS_R3
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_CHART_OVERLAP_SMOOTH
import TOD6_HORIZON_ACTUAL_HESSIAN_CHAIN_LOCAL_REPORT
import TOD6_HORIZON_ACTUAL_WEDGE_AFFINE_GRAPH_IMMERSION_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

set_option maxHeartbeats 700000 in
theorem ClassificationInput.actual_corner_normalized_phys_chart_connection
    (H : ClassificationInput (M:=M) (S:=S)) (p q : M) (hq : p ∈ (extChartAt STModel q).source)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) :
    let z := extChartAt STModel p p
    let Z := extChartAt STModel q p
    let R := fun w => L.symm (H.rechart q p w-z)
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    ContDiffAt ℝ ∞ R Z ∧ (∀ᶠ w in 𝓝 Z, ContDiffAt ℝ ∞ R w) ∧
      Injective (fderiv ℝ R Z) ∧ ConnectionMap (coordTensor H.g q) G R Z := by
  dsimp only
  let z := extChartAt STModel p p
  let Z := extChartAt STModel q p
  let R₀ := H.rechart q p
  let R := fun w => L.symm (R₀ w-z)
  have hRp : R₀ Z = z := H.rechart_val hq p
  have hR₀C := H.actual_rechart_smooth_on_original_overlap q p ((extChartAt STModel q).map_source hq)
    (show (extChartAt STModel q).symm Z ∈ (extChartAt STModel p).source by
      rw [(extChartAt STModel q).left_inv hq]; exact mem_extChartAt_source p)
  have hR₀N := H.actual_rechart_overlap_germ_around_original_point q p hq (mem_extChartAt_source p)
  have hRC (v : SpaceTimeModel) (hv : ContDiffAt ℝ ∞ R₀ v) : ContDiffAt ℝ ∞ R v :=
    L.symm.contDiff.contDiffAt.comp v (hv.sub contDiffAt_const)
  have hRZ := hRC Z hR₀C
  have hNearR : ∀ᶠ v in 𝓝 Z, ContDiffAt ℝ ∞ R v := by
    exact hR₀N.mono (fun v hv => hRC v hv.2.2)
  obtain ⟨hJ,hJ₂⟩ := horizon_corner_affine_postcompose_exact_two_jets R₀ Z z L
    (hR₀C.of_le (by simp)) (hR₀N.mono (fun y hy => hy.2.2.differentiableAt (by simp)))
  have hRInj : Injective (fderiv ℝ R Z) := by
    intro u v huv
    have h := (hJ u).symm.trans ((congrArg L huv).trans (hJ v))
    have hu := H.rechart_deriv hq (mem_extChartAt_source p) (chartBackward q p u)
    have hv := H.rechart_deriv hq (mem_extChartAt_source p) (chartBackward q p v)
    rw [chartForward_backward q p hq] at hu hv
    rw [hu,hv] at h
    have hBack := congrArg (chartBackward p p) h
    rw [chartBackward_forward p p (mem_extChartAt_source p),
      chartBackward_forward p p (mem_extChartAt_source p)] at hBack
    simpa only [chartForward_backward q p hq] using congrArg (chartForward q p) hBack
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  have hConn : ConnectionMap (coordTensor H.g q) G R Z := by
    exact horizon_corner_connection_in_actual_affine_normalization
      (coordTensor H.g q) (coordTensor H.g p) R₀ Z L
        (H.rechart_connection hq (mem_extChartAt_source p)) z hRp
        (H.actual_horizon_affine_center_has_same_connection_slots p L) hJ hJ₂
  exact ⟨hRZ,hNearR,hRInj,hConn⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_corner_normalized_phys_chart_connection
