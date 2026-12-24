import TOD2_REALIZATION_KN_ACTUAL_PRODUCT_CARRIER_MANIFOLD_R6
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Explicit readback of every actual four-dimensional product
chart used for the model exterior and its signed collars.
The sphere factor is one of the six original charts; the
radial factor really is the original radius on the open interval. -/
namespace EMClassification.KNConverse
open Set TopologicalSpace Function Filter
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem knActualProduct_chart_reads_original_tuple
    (U:Opens ℝ) (p:ℝ×U×KNUnitDirection) :
    let _ : ChartedSpace KNFourProductModel (ℝ×U×KNUnitDirection) := knActualCarrierCharts U
    ∃ (i:Fin 3) (b:Bool),
      p.2.2∈(knActualSphereHemisphereChart i b).source ∧
      ∀ q:ℝ×U×KNUnitDirection,
        chartAt KNFourProductModel p q=(q.1,q.2.1.val,knActualSphereHemisphereChart i b q.2.2) := by
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection := knOriginalUnitSphereChartedSpace
  let c := chartAt (ℝ×ℝ) p.2.2
  have cM := chart_mem_atlas (ℝ×ℝ) p.2.2
  change c∈range (fun q:Fin 3×Bool=>knActualSphereHemisphereChart q.1 q.2) at cM
  obtain ⟨⟨i,b⟩,E⟩ := cM
  change knActualSphereHemisphereChart i b=c at E
  have cS : p.2.2∈c.source := mem_chart_source (ℝ×ℝ) p.2.2
  refine ⟨i,b,?_,?_⟩
  · rwa [E]
  · intro q
    change (q.1,q.2.1.val,c q.2.2)=(q.1,q.2.1.val,knActualSphereHemisphereChart i b q.2.2)
    rw [E]

theorem kn_actual_smooth_on_open_from_own_written_germs
    {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace KNFourProductModel M] [ChartedSpace KNFourProductModel N]
    (g:M→N) (S:Set M) (So:IsOpen S) (G:ContinuousOn g S)
    (H:∀p∈S,∃Q:KNFourProductModel→KNFourProductModel,
      ContDiffAt ℝ ∞ Q (chartAt KNFourProductModel p p) ∧
      ((chartAt KNFourProductModel (g p)) ∘ g ∘ (chartAt KNFourProductModel p).symm)
        =ᶠ[𝓝 (chartAt KNFourProductModel p p)] Q) :
    ContMDiffOn (modelWithCornersSelf ℝ KNFourProductModel)
      (modelWithCornersSelf ℝ KNFourProductModel) ∞ g S := by
  intro p hp
  obtain ⟨Q,Qc,E⟩ := H p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff]
  refine ⟨(G p hp).continuousAt (So.mem_nhds hp),?_⟩
  have D := (Qc.congr_of_eventuallyEq E).contDiffWithinAt (s:=range (modelWithCornersSelf ℝ KNFourProductModel))
  simpa [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using D

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualProduct_chart_reads_original_tuple
#print axioms EMClassification.KNConverse.kn_actual_smooth_on_open_from_own_written_germs
