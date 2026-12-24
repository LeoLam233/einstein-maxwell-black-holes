import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_TRANSVERSE_PAST_NO_FRAME_R3
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
import NULL_AREA_ACTUAL_VOLUME_NEGATIVE_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

theorem horizon_corner_affine_box_metric_pair
    (G : Cov2) (z : SpaceTimeModel) (P : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (y u v : SpaceTimeModel) :
    chartB (nullFluxBoxMetric G z P) y u v = chartB G (z+P y) (P u) (P v) := by
  rw [← sum_smul_eAxis u,← sum_smul_eAxis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,chartB_axes,nullFluxBoxMetric_pair]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The same old physical null horizon graph is crossed by any new
physical timelike vertical. The Lorentz frame and all determinants
are obtained from the original metric, at the actual old center. -/
theorem ClassificationInput.ActualHorizonGraphBox.original_horizon_graph_transverse_to_timelike
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon)
    (w : SpaceTimeModel)
    (hTime : chartB (coordTensor H.g p) (extChartAt STModel p p) w w < 0) :
    fderiv ℝ (horizonActualGraphDefining D.b) 0 (D.L.symm w) ≠ 0 := by
  let z := extChartAt STModel p p
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let f := horizonActualGraphDefining D.b
  obtain ⟨r,hr,hSmooth,hRigid⟩ := hD
  have hC := hSmooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hF := (horizon_actual_graph_defining_fderiv D.b 0 (hC.differentiableAt (by simp))).2
  have hX : fluxBoxFrame 1 (by norm_num) (D.b 0,0) = 0 := by rw [D.center]; exact map_zero _
  rw [hX] at hF
  have hReg : fderiv ℝ f 0 ≠ 0 := by
    intro h
    have hv := congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A (fluxBoxFrame 1 (by norm_num) (1,0))) h
    rw [hF.fderiv] at hv
    obtain ⟨hU,hV⟩ := nullArea_fluxBoxFrame_one_coords (1:ℝ) (0:SpaceModel)
    change (fluxBoxFrame 1 (by norm_num) (1,0)) 0 = 1 at hU
    have he : (fluxBoxFrame 1 (by norm_num) (1,0)) 0 -
        fderiv ℝ D.b 0 (nullAreaGraphProjection (fluxBoxFrame 1 (by norm_num) (1,0))) = 0 := hv
    rw [hU,hV,map_zero,sub_zero] at he
    exact one_ne_zero he
  have hNull := (hRigid (0:SpaceModel) (mem_ball_self hr)).1
  dsimp only at hNull
  rw [hX] at hNull
  have hDet : IsUnit (G 0).det := by
    apply isUnit_iff_ne_zero.mpr
    unfold G nullFluxBoxMetric
    apply (lorentzMetric_det_negative _ _ ?_ ?_).ne
    · rw [map_zero,add_zero]
      exact actualWritten_lorentz_det_negative H.g H.lorentz p (mem_extChartAt_target p)
    · rw [fluxTransferMatrix_det]
      exact D.L.toLinearEquiv.isUnit_det'.ne_zero
  let k := chartGradient G f 0
  have hk0 : k ≠ 0 := by
    intro hk
    apply hReg
    ext u
    have hh := chartGradient_pair G f 0 u hDet
    change chartB G 0 u k = fderiv ℝ f 0 u at hh
    rw [hk,map_zero] at hh
    exact hh.symm
  let A := chartBackward p p
  let y := D.L k
  have hRead (u v : SpaceTimeModel) : chartB G 0 u v =
      H.g p (A (D.L u)) (A (D.L v)) := by
    rw [horizon_corner_affine_box_metric_pair, map_zero,add_zero,
      chartB_read_at_source H.g p p (mem_extChartAt_source p)]
  have hNon : A y ≠ 0 := by
    intro ho
    have hy : chartForward p p (A y) = y := chartForward_backward p p (mem_extChartAt_source p) y
    rw [ho,map_zero] at hy
    apply hk0
    exact D.L.injective (hy.symm.trans D.L.map_zero.symm)
  have hNull₀ : H.g p (A y) (A y) = 0 := by
    rw [←hRead]
    exact hNull
  intro hZero
  have hOrth := chartGradient_pair G f 0 (D.L.symm w) hDet
  change chartB G 0 (D.L.symm w) k = fderiv ℝ f 0 (D.L.symm w) at hOrth
  rw [hZero,hRead,D.L.apply_symm_apply] at hOrth
  have hOrth' := (actualMetric_symmetry H.g H.lorentz p (A y) (A w)).trans hOrth
  have hBad := actualLorentz_causalPerp_nonnegative H.g H.lorentz p (A y) (A w)
    hNon hNull₀.le hOrth'
  rw [←chartB_read_at_source H.g p p (mem_extChartAt_source p)] at hBad
  exact (not_le_of_gt hTime) hBad


end
end EMClassification
#print axioms EMClassification.horizon_corner_affine_box_metric_pair
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.original_horizon_graph_transverse_to_timelike
