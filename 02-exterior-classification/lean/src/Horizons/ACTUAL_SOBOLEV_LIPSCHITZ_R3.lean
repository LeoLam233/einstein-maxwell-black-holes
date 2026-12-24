import TOD6_HORIZON_WEAK_DIVERGENCE_ACCEPTS_LIPSCHITZ_R2
import TOD6_HORIZON_SCALED_MOLLIFICATION_VALUE_LIMIT
import TOD6_HORIZON_ELPNORM_DOMINATED_LIMIT_R3
import TOD6_HORIZON_CLM_TENDSTO_THREE_READS_R2
import TOD4_GRAPH_ACTUAL_COMPACT_H1_SOBOLEV_R4

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
namespace EMClassification
noncomputable section

/-- The chart Sobolev constant is uniform for the actual Lipschitz
compact cutoff, not just its smooth approximants, with the original
Lebesgue measure and the limit of its own derivatives. -/
theorem horizon_actual_sobolev_three_lipschitz :
    ∃ S : NNReal, ∀ (u : SpaceModel → ℝ) (C : NNReal), LipschitzWith C u →
      ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ x, ρ < ‖x‖ → u x = 0) →
      eLpNorm u 6 volume ≤ S * eLpNorm (fderiv ℝ u) 2 volume := by
  obtain ⟨S,hSob⟩ := horizon_sobolev_three_smooth
  refine ⟨S,?_⟩
  intro u C hu ρ hρ hSupp
  let O := closedBall (0 : SpaceModel) (ρ+1)
  let μ := (volume : Measure SpaceModel).restrict O
  have hO : MeasurableSet O := isClosed_closedBall.measurableSet
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  obtain ⟨hK,hKPos,hKc,hMass,hK₀⟩ := horizonUnitKernel_props
  let r := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  let φ := fun n => horizonScaledMollification u horizonUnitKernel (r n)
  have hSmooth (n : ℕ) : ContDiff ℝ 1 (φ n) :=
    (horizonScaledMollification_contDiff u horizonUnitKernel hu.continuous hK hKc (hr n).ne').of_le (by norm_num)
  have hZ : ∀ x, ρ < ‖x-(0:SpaceModel)‖ → u x = 0 := by simpa only [sub_zero] using hSupp
  have hS (n : ℕ) : tsupport (φ n) ⊆ O :=
    (horizonScaledMollification_compactly_supported u horizonUnitKernel 0 (hr n).le hZ hK₀).1.trans
      (closedBall_subset_closedBall (by linarith [hr₁ n]))
  have hSu : tsupport u ⊆ O := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (le_of_not_gt (fun h => hx (hSupp x h))).trans (by linarith)
  have hSK (n : ℕ) : HasCompactSupport (φ n) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hS n)
  let B := |u 0|+(C:ℝ)*ρ
  have hB (x : SpaceModel) : |u x| ≤ B := by
    by_cases hx : ρ < ‖x‖
    · rw [hSupp x hx,abs_zero]
      exact add_nonneg (abs_nonneg _) (mul_nonneg C.property hρ)
    · have hL := hu.dist_le_mul x 0
      rw [Real.dist_eq,dist_zero_right] at hL
      have hC := mul_le_mul_of_nonneg_left (le_of_not_gt hx) C.property
      calc
        |u x| = |(u x-u 0)+u 0| := congrArg abs (by ring)
        _ ≤ |u x-u 0|+|u 0| := abs_add_le _ _
        _ ≤ (C:ℝ)*ρ+|u 0| := add_le_add (hL.trans hC) le_rfl
        _ = B := add_comm _ _
  have hVal (n : ℕ) (x : SpaceModel) : ‖φ n x‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact horizonScaledMollification_uniform_value u horizonUnitKernel hu.continuous hK hKc.continuous
      hKPos hMass hB (r n) x
  have hDer (n : ℕ) (x : SpaceModel) : ‖fderiv ℝ (φ n) x‖ ≤ C :=
    horizonScaledMollification_fderiv_uniform u horizonUnitKernel hu hK hKc.continuous hKPos hMass (r n) x
  have hPt (x : SpaceModel) : Tendsto (fun n => φ n x) atTop (𝓝 (u x)) :=
    horizonScaledMollification_tendsto_value u horizonUnitKernel hu hK hKc.continuous
      hKPos hMass hK₀ r (fun n => (hr n).le) hr₀ x
  have hRead (i : Fin 3) := horizonScaledMollification_fderiv_ae_limit u horizonUnitKernel hu hK
    (hKc.of_le (by norm_num)) hMass ((EuclideanSpace.basisFun (Fin 3) ℝ) i) zero_le_one
    (horizonUnitKernel_fderiv_props ((EuclideanSpace.basisFun (Fin 3) ℝ) i)).2
    (horizonUnitKernel_fderiv_props ((EuclideanSpace.basisFun (Fin 3) ℝ) i)).1 r hr hr₀
  have hAll : ∀ᵐ x ∂(volume : Measure SpaceModel), ∀ i : Fin 3,
      Tendsto (fun n => fderiv ℝ (φ n) x ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
        atTop (𝓝 (fderiv ℝ u x ((EuclideanSpace.basisFun (Fin 3) ℝ) i))) :=
    ae_all_iff.mpr hRead
  have hL := ae_restrict_of_ae (s := O)
    (hAll.mono (fun x hx => horizon_written_CLM_tendsto_of_three_reads
      (fun n => fderiv ℝ (φ n) x) (fderiv ℝ u x) hx))
  have hdMe (n : ℕ) : AEStronglyMeasurable (fderiv ℝ (φ n)) μ :=
    ((hSmooth n).continuous_fderiv (by decide)).aestronglyMeasurable
  have hdMe₀ : AEStronglyMeasurable (fderiv ℝ u) μ :=
    (measurable_fderiv ℝ u).aestronglyMeasurable
  have hvT := horizon_eLpNorm_dominated_limit μ (p:=6) (by norm_num) φ u
    (fun _ => ENNReal.ofReal B ^ (6:ℝ))
    (fun n => (hSmooth n).continuous.aestronglyMeasurable) hu.continuous.aestronglyMeasurable
    (fun n => Eventually.of_forall (fun x => ENNReal.rpow_le_rpow
      (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hVal n x)) (by norm_num)))
    (by rw [lintegral_const]; finiteness) (Eventually.of_forall hPt)
  have hdT := horizon_eLpNorm_dominated_limit μ (p:=2) (by norm_num)
    (fun n => fderiv ℝ (φ n)) (fderiv ℝ u) (fun _ => (C:ℝ≥0∞) ^ (2:ℝ)) hdMe hdMe₀
    (fun n => Eventually.of_forall (fun x => ENNReal.rpow_le_rpow
      (by rw [← ofReal_norm,← ENNReal.ofReal_coe_nnreal];
          exact ENNReal.ofReal_le_ofReal (hDer n x)) (by norm_num)))
    (by rw [lintegral_const]; finiteness) hL
  have hOn (n : ℕ) : eLpNorm (φ n) 6 μ ≤ S*eLpNorm (fderiv ℝ (φ n)) 2 μ := by
    have h := hSob (φ n) (hSmooth n) (hSK n)
    rwa [Tod4.graphELpNorm_same_support_measure volume O hO (φ n) (hS n) 6,
      Tod4.graphELpNorm_same_support_measure volume O hO (fderiv ℝ (φ n))
        ((tsupport_fderiv_subset ℝ).trans (hS n)) 2] at h
  rw [Tod4.graphELpNorm_same_support_measure volume O hO u hSu 6,
    Tod4.graphELpNorm_same_support_measure volume O hO (fderiv ℝ u)
      ((tsupport_fderiv_subset ℝ).trans hSu) 2]
  exact le_of_tendsto_of_tendsto hvT
    ((ENNReal.continuous_const_mul (by simp : (S:ℝ≥0∞) ≠ ∞)).continuousAt.tendsto.comp hdT)
    (Eventually.of_forall hOn)

end
end EMClassification
#print axioms EMClassification.horizon_actual_sobolev_three_lipschitz