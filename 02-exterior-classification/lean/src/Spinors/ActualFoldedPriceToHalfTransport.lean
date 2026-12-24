import integration_tod3.SpinActualFoldedDoubleCutoff

/-! The concrete folded double budget pays the actual amplitude
transport in the selected half. For the copy the observing map is
the true reflection, and the scalar book has its arguments
exchanged. The source integral still belongs to the same compact
spinor and the same doubled volume. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

theorem actual_double_folded_price_goes_back_to_the_selected_physical_half
    {M : Type*} [MeasurableSpace M] (μ : Measure M) (W V : Set M) (Wm : MeasurableSet W)
    (ρ : M→M) (mp : MeasurePreserving ρ (μ.restrict W) (μ.restrict V))
    (F r : ℕ→M→ℝ) (src : ℕ→ℝ)
    (Fi : ∀ n,IntegrableOn (F n) W μ) (Fm : ∀ n,(∫ x in W,F n x ∂μ)≤src n)
    (rm : ∀ n,AEStronglyMeasurable (r n) (μ.restrict V))
    (price : ∀ n x,x∈W→0≤r n (ρ x) ∧ r n (ρ x)≤150*F n x)
    (sl : Tendsto src atTop (𝓝 0)) :
    (∀ n,IntegrableOn (r n) V μ) ∧
    (∀ n,(∫ x in V,r n x ∂μ)≤150*src n) ∧
    Tendsto (fun n=>∫ x in V,r n x ∂μ) atTop (𝓝 0) := by
  have H : AEMeasurable ρ (μ.restrict W) := mp.measurable.aemeasurable
  have Rmeas (n : ℕ) : AEStronglyMeasurable (r n) (Measure.map ρ (μ.restrict W)) :=
    mp.map_eq.symm ▸ rm n
  have RI (n : ℕ) : Integrable (r n ∘ ρ) (μ.restrict W) := by
    refine ((Fi n).const_mul 150).mono' ((Rmeas n).comp_aemeasurable H) ?_
    filter_upwards [ae_restrict_mem Wm] with x hx
    change ‖r n (ρ x)‖≤150*F n x
    rw [Real.norm_of_nonneg (price n x hx).1]
    exact (price n x hx).2
  have ri (n : ℕ) : IntegrableOn (r n) V μ := by
    change Integrable (r n) (μ.restrict V)
    rw [←mp.map_eq]
    exact (integrable_map_measure (Rmeas n) H).mpr (RI n)
  have f (n : ℕ) : (∫ x in V,r n x ∂μ)=∫ x in W,r n (ρ x) ∂μ :=
    (actual_double_copy_half_transport_reads_original_same_integral μ W V ρ mp (r n) (ri n)).2.symm
  have lo (n : ℕ) : 0≤∫ x in V,r n x ∂μ := by
    rw [f n]
    exact integral_nonneg_of_ae ((ae_restrict_mem Wm).mono fun x hx=>(price n x hx).1)
  have hi (n : ℕ) : (∫ x in V,r n x ∂μ)≤150*src n := by
    rw [f n]
    have U := integral_mono_ae (RI n) ((Fi n).const_mul 150)
      ((ae_restrict_mem Wm).mono fun x hx=>(price n x hx).2)
    rw [integral_const_mul] at U
    exact U.trans (mul_le_mul_of_nonneg_left (Fm n) (by norm_num))
  refine ⟨ri,hi,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall lo) (Eventually.of_forall hi)⟩
  simpa only [mul_zero] using sl.const_mul (150:ℝ)

#print axioms actual_double_folded_price_goes_back_to_the_selected_physical_half
end
end EMClassification.Tod3.SpinEnd