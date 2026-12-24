import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_CURVATURE_OPERATOR_R6
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_AFFINE_SPRAY_SMOOTH_R2
import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_BOX_DETA_NO_EXTRA_R2
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
private theorem native_screen_smooth_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (T : Finset Ix4)
    (f : Ix4 → E → F) (hf : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x => ∑ i ∈ T, f i x) U := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0:F)))
  | insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem native_screen_smooth_factor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set SpaceTimeModel} {f : SpaceTimeModel → ℝ} (h : ContDiffOn ℝ ∞ f U) (a : F) :
    ContDiffOn ℝ ∞ (fun x => f x • a) U := h.smul contDiffOn_const

/-- Every original affine graph box produces its own ambient Jacobi
operator and regularity, including the derivative of Γ in the
curvature. These data are not assumed of a separate Lorentz model. -/
theorem ClassificationInput.other_end_actual_affine_metric_pays_native_regular_spray_metric_and_radial_curvature_operator
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (z:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel) :
    let G:=nullFluxBoxMetric (coordTensor H.g p) z L
    let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' (extChartAt STModel p).target
    IsOpen O ∧ RegularSpray G O ∧ RegularWrittenMetric G O ∧
      (∀ w∈O,MetricConnectionAt G w) ∧ (∀ w i j,G w i j=G w j i) ∧
      ContinuousOn (chartGamma G) O ∧ ContinuousOn (chartB G) O ∧
      ∀ c:ℝ→GeodesicState,TrueGeodesicArc G O c (Icc (0:ℝ) 1) →
        ContinuousOn (fun t => horizonActualRadialCurvatureOperator G (c t).1 (c t).2) (Icc (0:ℝ) 1) := by
  dsimp only
  let e:=extChartAt STModel p
  let G:=nullFluxBoxMetric (coordTensor H.g p) z L
  let O:=(fun w:SpaceTimeModel => z+L w) ⁻¹' e.target
  have hO : IsOpen O := (isOpen_extChartAt_target p).preimage (continuous_const.add L.continuous)
  have hm (w:SpaceTimeModel) (hw:w∈O) := H.actual_horizon_affine_connection_and_jet p z L hw
  have hg := horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z L
  have hd (w:SpaceTimeModel) (hw:w∈O) : (G w).det≠0 :=
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hw)).ne
  have hSpray := horizon_written_spray_contDiffOn G hO hg hd
  have hΓ : ContDiffOn ℝ ∞ (chartGamma G) O := by
    unfold chartGamma
    apply native_screen_smooth_sum
    intro a _
    apply native_screen_smooth_sum
    intro i _
    apply native_screen_smooth_sum
    intro j _
    exact native_screen_smooth_factor (horizon_written_christoffel_contDiffOn G hO hg hd a i j) _
  have hD (i:Ix4) : ContinuousOn (fun w => fderiv ℝ (chartGamma G) w (eAxis i)) O := by
    intro w hw
    have hl : ContDiffAt ℝ ((0:WithTop ENat)+1) (chartGamma G) w := ((hΓ w hw).contDiffAt
      (hO.mem_nhds hw)).of_le (by simp)
    exact (hl.fderiv_right_succ.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  refine ⟨hO,?_,(fun w hw => ⟨(hm w hw).2,hd w hw,(hm w hw).1.symm⟩),
    (fun w hw => (hm w hw).1),nullArea_affineMetric_symm _ _ _ (coordTensor_symm H.g H.lorentz p),
    hΓ.continuousOn,(fun w hw => (hm w hw).1.B.continuousAt.continuousWithinAt),?_⟩
  · intro q hq
    exact ((hSpray q hq).contDiffAt ((hO.preimage continuous_fst).mem_nhds hq)).of_le (by simp)
  · intro c hc
    exact horizon_actual_radial_curvature_operator_continuous G hΓ.continuousOn hD
      (fun t ht => (hc.position_jet ht).continuousAt.continuousWithinAt)
      (fun t ht => (hc.velocity_jet ht).continuousAt.continuousWithinAt)
      (fun t ht => (hc t ht).1)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_affine_metric_pays_native_regular_spray_metric_and_radial_curvature_operator
