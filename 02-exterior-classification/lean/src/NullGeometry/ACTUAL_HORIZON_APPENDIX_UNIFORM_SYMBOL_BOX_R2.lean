import TOD6_ACTUAL_HORIZON_GEOMETRIC_GRAPH_BOX_R2
import TOD6_ACTUAL_PHYSICAL_SYMBOL_POSITIVE
import TOD6_HORIZON_APPENDIX_ACTUAL_COEFFICIENT_SMOOTH
import TOD6_HORIZON_APPENDIX_UNIFORM_SYMBOL_R3

open Set Filter Function Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput.ActualHorizonGraphBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}

theorem actual_box_uniform_appendix_symbol (D : H.ActualHorizonGraphBox p V) :
    ∃ r > 0, ∃ c > 0,
      let G := nullFluxBoxMetric (coordTensor H.g p) (extChartAt STModel p p) D.L
      ∀ Q ∈ closedBall (0 : SpaceModel × ℝ) r, ∀ a : SpaceModel,
        c*‖a‖^2 ≤ ∑ i : Fin 3,(∑ j : Fin 3,horizonPhysicalGraphA G Q.1 i Q.2 j*a j)*a i := by
  let z := extChartAt STModel p p
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let Y := fun Q : SpaceModel × ℝ => fluxBoxFrame 1 (by norm_num) (Q.2,Q.1)
  let X := fun a : SpaceTimeModel => z+D.L a
  let U := (extChartAt STModel p).target
  let O := X ⁻¹' U
  let v := D.L (eAxis 0)
  let B := fun Q => chartB (coordTensor H.g p) (X (Y Q)) v v
  have hX : Continuous X := continuous_const.add D.L.continuous
  have hY : Continuous Y := (fluxBoxFrame 1 (by norm_num)).continuous.comp
    (continuous_snd.prodMk continuous_fst)
  have hY₀ : Y 0 = 0 := (fluxBoxFrame 1 (by norm_num)).map_zero
  have hXY₀ : X (Y 0) = z := by rw [hY₀]; simp [X]
  have hz : z ∈ U := mem_extChartAt_target p
  have hN : Y ⁻¹' O ∈ 𝓝 (0 : SpaceModel × ℝ) := by
    apply ((isOpen_extChartAt_target p).preimage (hX.comp hY)).mem_nhds
    change X (Y 0) ∈ U
    rwa [hXY₀]
  have hG := fun i j => horizon_actual_affineMetric_smooth_on_written_domain H.g H.g_smooth p z D.L i j
  have hDet (y : SpaceTimeModel) (hy : y ∈ O) : (G y).det < 0 :=
    nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p hy)
  have hContB : ContinuousAt B (0:SpaceModel × ℝ) := by
    have hB := (actualChartB_smooth H.g H.g_smooth p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
    have hCv : ContinuousAt (fun _ : SpaceTimeModel => v) z := continuousAt_const
    have hBv := (hB.clm_apply hCv).clm_apply hCv
    exact hBv.comp_of_eq (hX.comp hY).continuousAt hXY₀
  have hNeg : B 0 < 0 := by simpa only [B,hXY₀,v] using D.verticalTimelike
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hN (hContB.eventually (Iio_mem_nhds hNeg)))
  have hA := (horizon_appendix_actual_coefficient_smooth G hG hDet).1
  obtain ⟨c,hc,hE⟩ := horizon_appendix_symbol_uniform G (isCompact_closedBall 0 r)
    (fun i j => (hA i j).continuousOn.mono (fun Q hQ => (hK hQ).1))
    (fun Q hQ a ha => H.actual_horizon_physical_graph_symbol_positive p
      (O:=U) Subset.rfl z D.L Q.1 Q.2 a ha (hK hQ).1 (hK hQ).2)
  exact ⟨r,hr,c,hc,hE⟩

end ClassificationInput.ActualHorizonGraphBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actual_box_uniform_appendix_symbol
