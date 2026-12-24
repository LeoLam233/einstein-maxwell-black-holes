import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import TOD6_ACTUAL_HORIZON_CENTER_STATIONARY_NONNEGATIVE_R4
import TOD6_ACTUAL_HORIZON_SMOOTH_PREGEODESIC_EXPANSION

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem original_ordinary_future_horizon_stationary_square_nonnegative
    {p : M} (hp : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) :
    0 ≤ H.g p (H.T p) (H.T p) := by
  obtain ⟨V,_,_,D,r,hr,hb,hR⟩ := H.original_future_horizon_smooth_physical_rigidity hp hpI
  let z := extChartAt STModel p p
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun x : SpaceModel => J (D.b x,x)
  let b := horizonActualGraphDefining D.b
  let k := chartGradient G b
  have hX₀ : X 0 = 0 := by
    change J (D.b 0,0) = _
    rw [D.center]
    exact J.map_zero
  have hN : chartB G 0 (k 0) (k 0) = 0 := by
    have h := (hR 0 (mem_ball_self hr)).1
    change chartB G (X 0) (k (X 0)) (k (X 0)) = 0 at h
    rwa [hX₀] at h
  have hb₀ := (hb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt
    (by simp)
  have hDiffX : DifferentiableAt ℝ b (X 0) := by
    have hπ : nullAreaGraphProjection (X 0) = 0 :=
      (nullArea_fluxBoxFrame_one_coords (D.b 0) 0).2
    have hbP : DifferentiableAt ℝ D.b (nullAreaGraphProjection (X 0)) := by rwa [hπ]
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).differentiableAt.sub
      (hbP.comp (X 0) nullAreaGraphProjection.differentiableAt)
  have hb' : DifferentiableAt ℝ b 0 := hX₀ ▸ hDiffX
  have hVert : fderiv ℝ b 0 (eAxis 0) ≠ 0 := by
    have h := horizon_graph_gradient_defining_vertical_unit D.b 0 hb₀
    change fderiv ℝ b (X 0) (eAxis 0) = 1 at h
    rw [hX₀] at h
    rw [h]
    exact one_ne_zero
  have hz := D.written_box 0 (mem_closedBall_self D.radius_pos.le)
  have hM := (H.actual_horizon_affine_connection_and_jet p z D.L hz).1
  have hU : IsUnit (G 0).det := isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _
      (actualWritten_lorentz_det_negative H.g H.lorentz p hz)).ne
  exact D.actual_horizon_center_stationary_square_nonnegative hp hb' hVert hM hU hN

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_ordinary_future_horizon_stationary_square_nonnegative