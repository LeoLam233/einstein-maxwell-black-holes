import TOD6_HORIZON_ACTUAL_NULL_NORMALIZATION_CORRECTION_UNIQUE
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_RECHART_JET_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Chart independence of the real unit-auxiliary-speed null
equation. This consumes the genuine metric connection transition
and the exact auxiliary metric readout on the same path germ. -/
theorem horizon_normalized_null_written_rechart
    (G G' : Cov2) (A A' : SpaceTimeModel → ChartBilinear)
    (f : SpaceTimeModel → SpaceTimeModel) (x v : ℝ → SpaceTimeModel) (t : ℝ)
    (hf : ContDiffAt ℝ (1+1) f (x t)) (hC : ConnectionMap G G' f (x t))
    (hG : MetricConnectionAt G (x t)) (hG' : MetricConnectionAt G' (f (x t)))
    (hA : DifferentiableAt ℝ A (x t)) (hA' : DifferentiableAt ℝ A' (f (x t)))
    (hSym : ∀ u w, A (x t) u w = A (x t) w u)
    (hSym' : ∀ u w, A' (f (x t)) u w = A' (f (x t)) w u)
    (hPos : 0 < A (x t) (v t) (v t))
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v
      (horizonNullAuxiliarySpeedCorrection G A (x t) (v t) • v t -
        chartGamma G (x t) (v t) (v t)) t) :
    let y := f ∘ x
    let w := fun s => fderiv ℝ f (x s) (v s)
    ((fun s => A' (y s) (w s) (w s)) =ᶠ[𝓝 t] fun s => A (x s) (v s) (v s)) →
    HasDerivAt y (w t) t ∧ HasDerivAt w
        (horizonNullAuxiliarySpeedCorrection G' A' (y t) (w t) • w t -
          chartGamma G' (y t) (w t) (w t)) t := by
  dsimp only
  intro hRead
  let y := f ∘ x
  let w := fun s => fderiv ℝ f (x s) (v s)
  let c := horizonNullAuxiliarySpeedCorrection G A (x t) (v t)
  have hy : HasDerivAt y (w t) t :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  obtain ⟨D,hD,hRel⟩ := horizon_generator_covariant_vector_rechart_jet G G' hf hC hG hG' hx hv
  have he : D = c • w t-chartGamma G' (y t) (w t) (w t) := by
    change D + chartGamma G' (y t) (w t) (w t) =
      fderiv ℝ f (x t) ((c • v t-chartGamma G (x t) (v t) (v t)) +
        chartGamma G (x t) (v t) (v t)) at hRel
    rw [sub_add_cancel,map_smul] at hRel
    exact eq_sub_of_add_eq hRel
  have hw : HasDerivAt w (c • w t-chartGamma G' (y t) (w t) (w t)) t := by
    simpa only [he] using hD
  have hPos' : 0 < A' (y t) (w t) (w t) := by
    exact hRead.eq_of_nhds.symm ▸ hPos
  have hSpeed₀ := horizon_null_auxiliary_normalized_arc_speed_jet G A x v t hSym hA hPos hx hv
  have hSpeed := hSpeed₀.congr_of_eventuallyEq hRead
  have hCorr := horizon_null_normalization_correction_unique G' A' y w t c hSym' hA' hPos' hy hw hSpeed
  exact ⟨hy,hCorr ▸ hw⟩

end
end EMClassification
#print axioms EMClassification.horizon_normalized_null_written_rechart
