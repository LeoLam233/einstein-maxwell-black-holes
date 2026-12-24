import TOD6_HORIZON_ACTUAL_GRAPH_NULL_PREGEODESIC_R3
import TOD6_ACTUAL_HORIZON_AFFINE_DUAL_MAXWELL_R2
import TOD6_HORIZON_LIGHT_SCREEN_FROM_WRITTEN_LORENTZ_R3
import TOD6_HORIZON_ACTUAL_AFFINE_LORENTZ_FRAME
import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2

open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
open Tod4
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_null_graph_dual_pullback_zero
    {D : Set M} (o : ActualOrientationOn D)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b : SpaceModel → ℝ) (x : SpaceModel) (hb : DifferentiableAt ℝ b x) :
    let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
    let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    let k := chartGradient G (horizonActualGraphDefining b)
    z₀+L (X x) ∈ (extChartAt STModel p).target →
    (extChartAt STModel p).symm (z₀+L (X x)) ∈ D →
    chartB G (X x) (k (X x)) (k (X x)) = 0 →
    (fun i => k (X x) i) ⬝ᵥ (Matrix.of (ricci G (X x)) *ᵥ fun j => k (X x) j) = 0 →
    ∀ a : SpaceModel, chartB (coordTensor (actualOrientedDual o H.g H.F) p) (z₀+L (X x))
      (L (k (X x))) (L (fderiv ℝ X x a)) = 0 := by
  dsimp only
  intro hz hD hN hRic a
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let G := nullFluxBoxMetric (coordTensor H.g p) z₀ L
  let r := horizonActualGraphDefining b
  let k := chartGradient G r
  have hG : IsUnit (G (X x)).det := isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hz)).ne
  have hSym (u v : SpaceTimeModel) : chartB G (X x) u v = chartB G (X x) v u := by
    simp only [G,nullFluxBoxMetric_bilinear]
    exact chartB_symm H.g H.lorentz p (z₀+L (X x)) (L u) (L v)
  have hNPair (v : SpaceTimeModel) : chartB G (X x) (k (X x)) v = fderiv ℝ r (X x) v :=
    (hSym _ _).trans (chartGradient_pair G r (X x) v hG)
  have hVert : chartB G (X x) (k (X x)) (eAxis 0) ≠ 0 :=
    ((hNPair _).trans (horizon_graph_gradient_defining_vertical_unit b x hb)).trans_ne one_ne_zero
  obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p z₀ (X x) L hz
  obtain ⟨U,V,hScr⟩ := horizon_lightScreen_from_written_Lorentz_frame _ E hE (k (X x))
  apply H.actual_horizon_affine_pullback_dualMaxwell_zero o p z₀ L hz
    (k (X x)) U V (eAxis 0) hD hScr hVert hN hRic
  rw [hNPair]
  exact (horizon_written_graph_tangent_iff_defining_kernel b hb _).mp ⟨a,rfl⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_null_graph_dual_pullback_zero
