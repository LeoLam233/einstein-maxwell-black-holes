import TOD6_HORIZON_ACTUAL_VERTICAL_JET_CONTINUOUS_R2
import TOD6_ACTUAL_UNIFORM_SYMBOL_WRITTEN_COMPACT_R3

open Set Filter Function Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The true upper and lower graphs share one physical written
timelike box; every interpolated graph reads uniformly elliptic
coefficients there, with actual vertical C¹ jets. -/
theorem actual_horizon_interpolated_graph_joint_box
    (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (b w : SpaceModel → ℝ) (hb : ContinuousAt b 0) (hw : ContinuousAt w 0)
    (hb₀ : b 0 = 0) (hw₀ : w 0 = 0) :
    let e := extChartAt STModel p
    let z := e p
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0 →
    ∃ r > 0, ∃ T > 0, ∃ c > 0, ∃ O : Set (ℝ × SpaceModel), IsOpen O ∧
      (∀ i j, ContDiffOn ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) O) ∧
      (∀ i, ContDiffOn ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphC G y.2 i y.1) O) ∧
      (∀ x ∈ closedBall (0 : SpaceModel) r, ∀ t ∈ Icc (-T) T, (t,x) ∈ O) ∧
      ∀ x ∈ closedBall (0 : SpaceModel) r,
      b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T ∧
      (∀ t ∈ Icc (-T) T,
        (∀ a : SpaceModel, c*‖a‖^2 ≤
          ∑ i : Fin 3, (∑ j : Fin 3, horizonPhysicalGraphA G x i t j * a j)*a i) ∧
        (∀ i j, ContDiffAt ℝ 1 (fun u => horizonPhysicalGraphA G x i u j) t) ∧
        (∀ i, ContDiffAt ℝ 1 (horizonPhysicalGraphC G x i) t)) := by
  dsimp only
  intro ht
  let e := extChartAt STModel p
  let z := e p
  let J := fluxBoxFrame 1 (by norm_num)
  let F := fun y : ℝ×SpaceModel => z+L (J y)
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  let A := fun q => chartB (coordTensor H.g p) q (L (eAxis 0)) (L (eAxis 0))
  have hF : Continuous F := continuous_const.add (L.continuous.comp J.continuous)
  have hF₀ : F 0 = z := by simp [F]
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hAc : ContinuousAt A z :=
    ((((actualMetricJetAt H.g H.g_smooth p z hz).chartB_diff.continuousAt).clm_apply continuousAt_const).clm_apply continuousAt_const)
  have hFLim : Tendsto F (𝓝 0) (𝓝 z) := by
    rw [← hF₀]
    exact hF.continuousAt.tendsto
  have hNear : ∀ᶠ y : ℝ×SpaceModel in 𝓝 0, F y ∈ e.target ∧ A (F y) < 0 :=
    (hFLim.eventually ((isOpen_extChartAt_target p).mem_nhds hz)).and
      ((hAc.tendsto.comp hFLim).eventually (Iio_mem_nhds ht))
  obtain ⟨U,hUN,hUO,hU₀⟩ := _root_.mem_nhds_iff.mp hNear
  obtain ⟨T,hT,hKU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hUO.mem_nhds hU₀)
  have hBox : closedBall (0:ℝ×SpaceModel) T ⊆ {y | F y ∈ e.target ∧ A (F y) < 0} :=
    hKU.trans hUN
  have hC1 (y : ℝ×SpaceModel) (hy : y ∈ U) :
      (∀ i j, ContDiffAt ℝ 1 (fun q : ℝ×SpaceModel => horizonPhysicalGraphA G q.2 i q.1 j) y) ∧
      (∀ i, ContDiffAt ℝ 1 (fun q : ℝ×SpaceModel => horizonPhysicalGraphC G q.2 i q.1) y) := by
    have hZ := (hUN hy).1
    have hD : (G (J y)).det < 0 := nullArea_affineMetric_det_negative _ _ _ _
      (actualWritten_lorentz_det_negative H.g H.lorentz p hZ)
    exact horizon_actual_physical_graphCoefficients_joint_C1 G
      (nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth p z (J y) L hZ) hD
  let K := closedBall (0 : ℝ×SpaceModel) T
  obtain ⟨c,hc,hEll⟩ := H.actual_horizon_uniform_symbol_on_written_compact p
    (O:=e.target) Subset.rfl z L (isCompact_closedBall (0 : ℝ×SpaceModel) T) hBox
  have hB₀ : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb₀] using hb.tendsto
  have hW₀ : Tendsto w (𝓝 0) (𝓝 0) := by simpa only [hw₀] using hw.tendsto
  have hN : Icc (-T) T ∈ 𝓝 (0:ℝ) :=
    mem_of_superset ((isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hT,hT⟩)) Ioo_subset_Icc_self
  obtain ⟨r,hR,hRBox⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hB₀.eventually hN).and ((hW₀.eventually hN).and (closedBall_mem_nhds (0:SpaceModel) hT)))
  have hRead (x : SpaceModel) (hx : x ∈ closedBall 0 r) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      (t,x) ∈ K := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (abs_le.mpr ht) (by simpa only [mem_closedBall,dist_zero_right] using (hRBox hx).2.2)
  refine ⟨r,hR,T,hT,c,hc,U,hUO,
    (fun i j y hy => ((hC1 y hy).1 i j).contDiffWithinAt),
    (fun i y hy => ((hC1 y hy).2 i).contDiffWithinAt),
    (fun x hx t ht => hKU (hRead x hx t ht)),?_⟩
  intro x hx
  have h := hRBox hx
  refine ⟨h.1,h.2.1,?_⟩
  intro t hTt
  have hxK : (t,x) ∈ K := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (abs_le.mpr hTt) (by simpa only [mem_closedBall,dist_zero_right] using h.2.2)
  have hZ := (hBox hxK).1
  have hD : (G (J (t,x))).det < 0 := nullArea_affineMetric_det_negative _ _ _ _
    (actualWritten_lorentz_det_negative H.g H.lorentz p hZ)
  exact ⟨hEll (t,x) hxK,
    horizon_actual_graph_vertical_C1 G (nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth
      p z (J (t,x)) L hZ) hD⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_interpolated_graph_joint_box