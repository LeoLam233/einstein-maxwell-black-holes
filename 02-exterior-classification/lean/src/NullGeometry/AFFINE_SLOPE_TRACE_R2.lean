import NULL_AREA_GRAPH_FLUX_INTEGRABLE_GLOBAL_R2
import NULL_AREA_ACTUAL_BEAM_BOX_HIT_COORDS

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Each horizontal graph trace, considered separately, is
integrable by support of the actual weighted component and the
Lipschitz bound. This pays the Fubini transport of that trace. -/
theorem nullArea_affine_slopeTrace_integrable {b : SpaceModel → ℝ} {K : NNReal}
    (hb : LipschitzWith K b) (i : Fin 3) {W : SpaceTimeModel → ℝ}
    (hW : Continuous W) (hK : HasCompactSupport W) :
    let J := fluxBoxFrame 1 (by norm_num)
    Integrable (fun y => fderiv ℝ b y (nullAreaWrittenAxis i) * W (J (b y,y))) := by
  let J := fluxBoxFrame 1 (by norm_num)
  let T := fun y => J (b y,y)
  let C := nullAreaGraphProjection '' tsupport W
  let v := fun y => W (T y)
  have hTC : ∀ y, nullAreaGraphProjection (T y) = y :=
    fun y => (nullArea_fluxBoxFrame_one_coords (b y) y).2
  have hv : Continuous v :=
    hW.comp (J.continuous.comp (hb.continuous.prodMk continuous_id))
  have hV (y : SpaceModel) (hy : y ∉ C) : v y = 0 := by
    by_contra hn
    exact hy ⟨T y,subset_closure hn,hTC y⟩
  have hC : IsCompact C := hK.image nullAreaGraphProjection.continuous
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn hv.continuousOn
  let w := fun y => fderiv ℝ b y (nullAreaWrittenAxis i) * v y
  have hm : Measurable w := (measurable_fderiv_apply_const ℝ b _).mul hv.measurable
  have hI : IntegrableOn w C := by
    let _ : IsFiniteMeasure (volume.restrict C) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
    apply Integrable.of_bound hm.aestronglyMeasurable ((K:ℝ) * ‖nullAreaWrittenAxis i‖ * max 0 M)
    filter_upwards [ae_restrict_mem hC.isClosed.measurableSet] with y hy
    have hD : ‖fderiv ℝ b y (nullAreaWrittenAxis i)‖ ≤ (K:ℝ) * ‖nullAreaWrittenAxis i‖ :=
      ((fderiv ℝ b y).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz (𝕜:=ℝ) hb) (norm_nonneg _))
    change ‖fderiv ℝ b y (nullAreaWrittenAxis i) * v y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hD ((hM y hy).trans (le_max_right _ _)) (norm_nonneg _) (by positivity)
  have he : C.indicator w = w := by
    funext y
    by_cases hy : y ∈ C
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]
      change 0 = fderiv ℝ b y (nullAreaWrittenAxis i) * v y
      rw [hV y hy,mul_zero]
  change Integrable w
  rw [← he]
  exact hI.integrable_indicator hC.isClosed.measurableSet

end
end EMClassification
#print axioms EMClassification.nullArea_affine_slopeTrace_integrable
