import TOD6_ACTUAL_HORIZON_SMOOTH_PREGEODESIC_EXPANSION
import TOD6_HORIZON_WRITTEN_SMOOTH_GRAPH_GEOMETRY_DATA_R4
import TOD6_HORIZON_ACTUAL_GRAPH_SCREEN_RIGIDITY_R6
import TOD6_HORIZON_SMOOTH_GRAPH_WEAK_TO_CONORMAL_DIVERGENCE
import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME
import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3
import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import TOD6_HORIZON_ACTUAL_GRAPH_ZERO_EXPANSION_R3
import TOD6_HORIZON_NULL_SHAPE_ACTUAL_IMMERSION_TANGENT

open Set Filter Function MeasureTheory Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 850000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The original smooth null graph with its homogeneous conormal
equation is actually totally geodesic and its null Maxwell
contraction vanishes on its entire physical tangent space. -/
theorem actual_horizon_smooth_graph_totally_geodesic_and_Maxwell
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) {U : Set SpaceModel} (hU : IsOpen U)
    (hb : ContDiffOn ℝ ∞ b U) :
    let X := fun x : SpaceModel => fluxBoxFrame 1 (by norm_num) (b x,x)
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let k := chartGradient G (horizonActualGraphDefining b)
    (∀ x ∈ U, z₀+L (X x) ∈ (extChartAt STModel p).target) →
    (∀ x ∈ U, chartB G (X x) (k (X x)) (k (X x)) = 0) →
    (∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U →
      (∫ x, ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (b x) j*
        fderiv ℝ b x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (b x))*
        fderiv ℝ ψ x (nullAreaWrittenAxis i)) = 0) →
    ∀ x ∈ U,
      (∀ a b : SpaceModel, ∃ c : SpaceModel, fderiv ℝ X x c = immersionSecond G X x a b) ∧
      (fun i => k (X x) i) ⬝ᵥ (Matrix.of (ricci G (X x)) *ᵥ fun j => k (X x) j) = 0 ∧
      (∀ u v, chartB G (X x) (k (X x)) u = 0 → chartB G (X x) (k (X x)) v = 0 →
        chartB G (X x) (chartCovariantVectorSlot G k (X x) u) v = 0) ∧
      (∀ a : SpaceModel, chartB (coordTensor H.F p) (z₀+L (X x))
        (L (k (X x))) (L (fderiv ℝ X x a)) = 0) := by
  dsimp only
  intro hMap hNull hWeak
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun x : SpaceModel => J (b x,x)
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  have hR := H.actual_horizon_smooth_graph_pregeo_expansion p z₀ L b hU hb hMap hNull hWeak
  have hDefs := hR.data
  have hNear := hR.near
  have hUnits := hR.units
  have hPre := hR.pregeo
  have hExp := hR.expansion
  intro x hx
  obtain ⟨hb₀,hk₀,hκ₀,hM,_⟩ := hDefs x hx
  obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p z₀ (X x) L (hMap x hx)
  obtain ⟨U₀,V₀,hScr⟩ := horizon_lightScreen_from_written_Lorentz_frame _ E hE (k (X x))
  have hD : IsUnit (G (X x)).det := (hUnits x hx).self_of_nhds
  have hNormal₀ (v : SpaceTimeModel) :
      chartB G (X x) (k (X x)) v = fderiv ℝ r (X x) v :=
    (hM.symm _ _).trans (chartGradient_pair G r (X x) v hD)
  have hVert : chartB G (X x) (k (X x)) (eAxis 0) ≠ 0 :=
    ((hNormal₀ _).trans (horizon_graph_gradient_defining_vertical_unit b x
      (hb₀.differentiableAt (by norm_num)))).trans_ne one_ne_zero
  have hkne : k (X x) ≠ 0 := by
    intro he
    exact hVert (by rw [he,map_zero]; rfl)
  obtain ⟨hShape,hRic⟩ := horizon_actual_graph_screen_rigidity G b hb₀ U₀ V₀ hScr hM
    (hNear x hx) hk₀ hκ₀ (hUnits x hx)
    ((hU.eventually_mem hx).mono (fun y hy => ⟨hNull y hy,hPre y hy⟩))
    ((hU.eventually_mem hx).mono (fun y hy => hExp y hy))
    (H.actual_horizon_affine_null_Ricci_nonnegative p z₀ L (hMap x hx) (k (X x)) hkne (hNull x hx))
  have hNormal (y : SpaceModel) (hy : y ∈ U) (a : SpaceModel) :
      chartB G (X y) (k (X y)) (fderiv ℝ X y a) = 0 := by
    have hm : MetricConnectionAt G (X y) := (hDefs y hy).2.2.2.1
    have he : chartB G (X y) (k (X y)) (fderiv ℝ X y a) =
        fderiv ℝ r (X y) (fderiv ℝ X y a) :=
      (hm.symm _ _).trans (chartGradient_pair G r (X y) _ (hUnits y hy).self_of_nhds)
    exact he.trans ((horizon_written_graph_tangent_iff_defining_kernel b
      ((hDefs y hy).1.differentiableAt (by norm_num)) _).mp ⟨a,rfl⟩)
  constructor
  · intro a c
    have hImm := horizon_null_shape_vanishes_implies_immersion_tangent G X k
      ((J.contDiff.contDiffAt).comp x (hb₀.prodMk contDiffAt_id))
      (hk₀.differentiableAt (by norm_num)) hM
      ((hU.eventually_mem hx).mono (fun y hy e => hNormal y hy e))
      (fun u v => hShape (fderiv ℝ X x u) (fderiv ℝ X x v)
        (hNormal x hx u) (hNormal x hx v)) a c
    let W := immersionSecond G X x a c
    have hKer : fderiv ℝ r (X x) W = 0 := (hNormal₀ W).symm.trans hImm
    change ∃ v : SpaceModel, fderiv ℝ X x v = W
    exact (horizon_written_graph_tangent_iff_defining_kernel b
      (hb₀.differentiableAt (by norm_num)) W).mpr hKer
  · refine ⟨hRic,hShape,?_⟩
    intro a
    exact H.actual_horizon_affine_pullback_Maxwell_zero p z₀ L
      (hMap x hx) (k (X x)) U₀ V₀ (eAxis 0) hScr hVert (hNull x hx) hRic
      (fderiv ℝ X x a) (hNormal x hx a)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_smooth_graph_totally_geodesic_and_Maxwell
