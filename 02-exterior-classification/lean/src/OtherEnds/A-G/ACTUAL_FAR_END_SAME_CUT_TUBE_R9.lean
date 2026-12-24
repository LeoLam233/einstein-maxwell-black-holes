import TOD6_OTHER_END_ACTUAL_ARBITRARY_END_STRICT_AF_METRIC_R7
import TOD6_OTHER_END_ACTUAL_TRANSVERSE_IMMERSION_TUBE_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_written_initial_end_smooth_at
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (m : M) (x : SpaceModel) (hx : E.R₀ < ‖x‖) (hm : E.ι x ∈ (extChartAt STModel m).source) :
    ContDiffAt ℝ ∞ ((extChartAt STModel m) ∘ E.ι) x := by
  have hU : IsOpen {x : SpaceModel | E.R₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hi := E.smooth.contMDiffAt (hU.mem_nhds hx)
  have hD : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ (extChartAt STModel m)
      (chartAt SpaceTimeModel m).source := contMDiffOn_extChartAt
  have hDm : E.ι x ∈ (chartAt SpaceTimeModel m).source := by simpa only [extChartAt_source] using hm
  have hd := hD.contMDiffAt ((chartAt SpaceTimeModel m).open_source.mem_nhds hDm)
  exact contMDiffAt_iff_contDiffAt.mp (hd.comp x hi)

theorem ClassificationInput.other_end_actual_far_end_has_same_null_transverse_tube
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ max E.R₀ 1, ∀ x : SpaceModel, R < ‖x‖ → ∀ m : M,
      E.ι x ∈ (extChartAt STModel m).source → ∀ k : SpaceTimeModel, k ≠ 0 →
      chartB (coordTensor H.g m) (extChartAt STModel m (E.ι x)) k k = 0 →
      ∃ K : OpenPartialHomeomorph (SpaceModel × ℝ) SpaceTimeModel, (x,0) ∈ K.source ∧
        (∀ z, K z = extChartAt STModel m (E.ι z.1)+z.2 • k) ∧
        ContDiffAt ℝ ∞ K.symm (extChartAt STModel m (E.ι x)) := by
  obtain ⟨R,hR,hMetric⟩ := H.other_end_actual_uniform_written_metric_comparison E
  refine ⟨R,hR,fun x hx m hm k hk hNull => ?_⟩
  let j := (extChartAt STModel m) ∘ E.ι
  let L := fderiv ℝ j x
  let B := chartB (coordTensor H.g m) (j x)
  have hj : ContDiffAt ℝ ∞ j x := H.other_end_actual_written_initial_end_smooth_at E m x
    ((le_max_left E.R₀ 1).trans_lt (hR.trans_lt hx)) hm
  have hLow (v : SpaceModel) : ‖v‖^2/2 ≤ B (L v) (L v) :=
    hMetric x hx m hm v
  have hZero (v : SpaceModel) (hv : L v = 0) : v = 0 := by
    by_contra hn
    have h := (half_pos (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le (hLow v)
    simp only [hv,map_zero,lt_irrefl] at h
  have hInj : Injective L := by
    intro v w h
    exact sub_eq_zero.mp (hZero _ (by rw [map_sub,h,sub_self]))
  have hTrans (v : SpaceModel) : L v ≠ k := by
    intro h
    by_cases hv : v = 0
    · exact hk (by simpa [hv] using h.symm)
    · have hh := (half_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hLow v)
      change B k k = 0 at hNull
      rw [h,hNull] at hh
      exact (lt_irrefl 0) hh
  have hDim : Module.finrank ℝ (SpaceModel × ℝ) = Module.finrank ℝ SpaceTimeModel := by
    simp [SpaceModel,SpaceTimeModel,Module.finrank_prod]
  exact other_end_actual_transverse_immersion_produces_smooth_tube j x hj k hInj hTrans hDim

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_written_initial_end_smooth_at
#print axioms EMClassification.ClassificationInput.other_end_actual_far_end_has_same_null_transverse_tube