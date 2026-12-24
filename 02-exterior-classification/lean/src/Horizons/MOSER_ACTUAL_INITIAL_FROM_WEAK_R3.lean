import TOD6_HORIZON_MOSER_ACTUAL_POWER_ENERGY_BOUNDED_DATA
import TOD6_HORIZON_MOSER_LOG_ENERGY_INITIAL_CORE_R2
import TOD6_HORIZON_MOSER_ACTUAL_RADIAL_PAIR
import TOD6_HORIZON_LOCAL_LIPSCHITZ_GAP_EXTENSION_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The p=0 logarithmic test costs a uniform outer cutoff, and its
energy controls the true gradient on any measurable inner core. -/
theorem horizon_moser_actual_initial_energy_from_log_weak :
    ∃ K > 0, ∀ (z : SpaceModel → ℝ)
      {Cz CW MW : NNReal} (_hz : LipschitzWith Cz z)
      (_hWLip : LipschitzWith CW (fun x => 1 + max 0 (z x)))
      (_hWb : ∀ x, |1+max 0 (z x)| ≤ MW)
      (AD J : SpaceModel → SpaceModel) (B : SpaceModel → ℝ)
      {c M J₀ C : ℝ} (_hc : 0 < c) (_hM : 0 ≤ M) (_hJ : 0 ≤ J₀) (_hC : 0 ≤ C)
      {s t : ℝ} (_hs : 0 ≤ s) (_hst : s < t)
      (Q : Set SpaceModel) (_hQ : MeasurableSet Q) (_hQin : Q ⊆ closedBall 0 s),
    let μ := (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) t)
    AEStronglyMeasurable AD μ → AEStronglyMeasurable J μ → AEStronglyMeasurable B μ →
    (∃ B₀ : ℝ, ∀ᵐ x ∂μ, |B x| ≤ B₀) →
    (∀ᵐ x ∂μ, c*‖fderiv ℝ z x‖^2-C ≤ B x) →
    (∀ᵐ x ∂μ, 0 ≤ inner ℝ (AD x) (horizonWrittenDualVector (fderiv ℝ z x)) ∧
      ‖AD x‖ ≤ M*‖fderiv ℝ z x‖ ∧ ‖J x‖ ≤ J₀) →
    (∀ (f : SpaceModel → ℝ) (L : NNReal), LipschitzWith L f → (∀ x, 0 ≤ f x) →
      tsupport f ⊆ closedBall 0 t →
      0 ≤ ∫ x, -inner ℝ (AD x+J x) (horizonWrittenDualVector (fderiv ℝ f x))-f x*B x ∂μ) →
    (∫ x in Q, ‖fderiv ℝ z x‖^2) ≤
      ((C+J₀+(4*M^2/c+J₀)*(2*K/(t-s))^2)*(μ univ).toReal)/(c/2) := by
  obtain ⟨K,hK,hRad⟩ := horizon_moser_actual_radial_pair
  refine ⟨K,hK,?_⟩
  intro z Cz CW MW hz hWLip hWb AD J B c M J₀ C hc hM hJ hC s t hs hst Q hQ hQin μ
    hMeA hMeJ hMeB hB hCoer hAcc hWeak
  obtain ⟨B₀,hB₀⟩ := hB
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let η := horizonMoserRadialCutoff (0 : SpaceModel) s t
  let W := fun y => 1+max 0 (z y)
  let Cη : NNReal := ⟨2*K/(t-s),by positivity⟩
  have hW₁ (x : SpaceModel) : 1 ≤ W x := le_add_of_nonneg_right (le_max_left _ _)
  obtain ⟨hηB,hOne,⟨L,hψLip⟩,hψ₀,hψS,_,_,_⟩ := hRad W hWLip hW₁ hWb 0 hs hst
  have hη : Differentiable ℝ η :=
    (horizonMoserRadialCutoff_props 0 hs hst).1.differentiable (by norm_num)
  have hηLip : LipschitzWith Cη η := lipschitzWith_of_nnnorm_fderiv_le hη (fun x => (hηB x).2.2)
  have hPosDiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun y => max 0 (z y)) x :=
    ae_restrict_of_ae ((horizon_positive_part_lipschitz z hz).ae_differentiableAt
      (μ:=(volume : Measure SpaceModel)))
  let ψ := fun y => η y^2*W y^0
  obtain ⟨_,hIη,hID,hIZ,hEnergy⟩ :=
    horizon_moser_actual_power_energy_bounded_data μ η z 0 hη hηLip
      (fun x => ⟨(hηB x).1,(hηB x).2.1⟩) hz hWLip hWb hPosDiff AD J B hMeA hMeJ hMeB hB₀
      hc hM hJ hCoer hAcc (hWeak ψ L hψLip hψ₀ hψS)
  have hQout : Q ⊆ closedBall (0:SpaceModel) t :=
    hQin.trans (closedBall_subset_closedBall hst.le)
  have hμQ : μ.restrict Q = (volume : Measure SpaceModel).restrict Q := by
    rw [Measure.restrict_restrict hQ,inter_eq_left.mpr hQout]
  rw [← hμQ]
  apply horizon_moser_log_energy_to_initial_core μ hQ η z hc (add_nonneg hC hJ) (by positivity)
    (Eventually.of_forall (fun x => ⟨(hηB x).1,(hηB x).2.1⟩))
    (fun x hx => hOne x (hQin hx)) (Eventually.of_forall (fun x => (hηB x).2.2))
  · simpa only [pow_zero,one_mul] using hIZ
  · simpa only [pow_zero,one_mul] using hIη
  · simpa only [pow_zero,one_mul] using hID
  · simpa using hEnergy

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_initial_energy_from_log_weak
