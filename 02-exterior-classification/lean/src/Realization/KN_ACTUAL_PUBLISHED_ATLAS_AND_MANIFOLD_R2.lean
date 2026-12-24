import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_FOUR_AXIS_MODEL
import TOD2_REALIZATION_KN_ACTUAL_BOTH_COLLARS_SMOOTH_GLUE_R6
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The same exact signed atlas written in the manuscript's four
published axes, with no change of physical point, overlap or topology. -/
namespace EMClassification
open Set Function Topology
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {E F X:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace E X]

@[instance_reducible] def actualLinearReceivingChartedSpace (L:E≃L[ℝ]F) : ChartedSpace F X where
  atlas := (fun e=>e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas E X
  chartAt x := (chartAt E x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source E x,by simp⟩
  chart_mem_atlas x := ⟨chartAt E x,chart_mem_atlas E x,rfl⟩

theorem actual_linear_receiving_atlas_has_same_smooth_transition
    [IsManifold (modelWithCornersSelf ℝ E) ∞ X] (L:E≃L[ℝ]F) :
    let _ : ChartedSpace F X:=actualLinearReceivingChartedSpace L
    IsManifold (modelWithCornersSelf ℝ F) ∞ X := by
  let _ : ChartedSpace F X:=actualLinearReceivingChartedSpace L
  let K:=L.toHomeomorph.toOpenPartialHomeomorph
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℝ F) ∞ X
  intro u v U V
  rcases U with ⟨a,A,rfl⟩
  rcases V with ⟨b,B,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,range_id,preimage_id,inter_univ]
  let S:=((a.trans K).symm.trans (b.trans K)).source
  have maps : MapsTo L.symm S (a.symm.trans b).source := by
    intro z Z
    have H : z∈(a.trans K).target ∧ (a.trans K).symm z∈(b.trans K).source := Z
    have H₁ := H.1
    rw [OpenPartialHomeomorph.trans_target] at H₁
    have h1 : L.symm z∈a.target := H₁.2
    have H₂ := H.2
    rw [OpenPartialHomeomorph.trans_source] at H₂
    have h2 : a.symm (L.symm z)∈b.source := H₂.1
    exact ⟨h1,h2⟩
  have M := (contDiffGroupoid ∞ (modelWithCornersSelf ℝ E)).compatible A B
  have C : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source :=
    (contMDiffOn_of_mem_contDiffGroupoid M).contDiffOn
  have D := L.contDiff.comp_contDiffOn (C.comp L.symm.contDiff.contDiffOn maps)
  change ContDiffOn ℝ ∞ ((a.trans K).symm.trans (b.trans K)) S
  exact D.congr (fun _ _=>rfl)

end

namespace KNConverse
open ConverseGlue
theorem kn_actual_original_exterior_has_published_four_axis_manifold (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    IsManifold STModel ∞ (KNExteriorCarrier P) := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (KNExteriorCarrier P) :=
    kn_actual_exterior_carrier_manifold P
  exact actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel

theorem kn_actual_original_attached_carrier_has_published_four_axis_manifold
    (P:Parameters) (lo hi:ℝ) (lo0:lo<outer P) (hi0:outer P<hi) :
    let e:=knOriginalAllSignedTransitions P lo hi lo0 hi0
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi) := knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space e):=originalGluedChartedSpace e
    let _ : ChartedSpace SpaceTimeModel (Space e):=actualLinearReceivingChartedSpace knProductToPublishedModel
    IsManifold STModel ∞ (Space e) := by
  intro e
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel (KNSignedCollarCarrier lo hi) := knActualSignedProductCharts lo hi
  let _ : ChartedSpace KNFourProductModel (Space e) := originalGluedChartedSpace e
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (Space e) :=
    kn_actual_both_original_physical_collars_glue_smooth P lo hi lo0 hi0
  exact actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel

end KNConverse
end EMClassification
#print axioms EMClassification.actual_linear_receiving_atlas_has_same_smooth_transition
#print axioms EMClassification.KNConverse.kn_actual_original_exterior_has_published_four_axis_manifold
#print axioms EMClassification.KNConverse.kn_actual_original_attached_carrier_has_published_four_axis_manifold
