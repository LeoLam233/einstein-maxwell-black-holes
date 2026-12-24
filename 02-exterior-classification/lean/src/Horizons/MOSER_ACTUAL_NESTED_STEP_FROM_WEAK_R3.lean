import TOD6_HORIZON_MOSER_ACTUAL_POWER_ENERGY_BOUNDED_DATA
import TOD6_HORIZON_MOSER_ACTUAL_POWER_TO_MOMENT_R3
import TOD6_HORIZON_MOSER_ACTUAL_RADIAL_PAIR
import TOD6_HORIZON_LOCAL_LIPSCHITZ_GAP_EXTENSION_R2
import TOD6_HORIZON_MOSER_POSPART_DERIV_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Once the original logarithmic weak form has been read in true
chart coordinates, every Moser moment step uses those same
coefficients and the true radial cutoff; no moment is assumed. -/
theorem horizon_moser_actual_nested_step_from_log_weak :
    ∃ K > 0, ∃ S : NNReal, ∀ (z : SpaceModel → ℝ)
      {Cz CW MW : NNReal} (_hz : LipschitzWith Cz z)
      (_hWLip : LipschitzWith CW (fun y => 1+max 0 (z y)))
      (_hWb : ∀ x, |1+max 0 (z x)| ≤ MW)
      (AD J : SpaceModel → SpaceModel) (B : SpaceModel → ℝ)
      {c M J₀ C : ℝ} (_hc : 0 < c) (_hM : 0 ≤ M) (_hJ : 0 ≤ J₀) (_hC : 0 ≤ C)
      (n : ℕ) (_hn : 0 < n) {s t : ℝ} (_hs : 0 ≤ s) (_hst : s < t) (_hg : t-s ≤ 1),
    let μ := (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) t)
    let W := fun x => 1+max 0 (z x)
    let p := (2:ℝ)*(n:ℝ)
    let A := (C+J₀)/c+J₀^2/c^2+(2+4*M^2/c^2+J₀/c)*(2*K)^2
    AEStronglyMeasurable AD μ → AEStronglyMeasurable J μ → AEStronglyMeasurable B μ →
    (∃ B₀ : ℝ, ∀ᵐ x ∂μ, |B x| ≤ B₀) →
    (∀ᵐ x ∂μ, c*‖fderiv ℝ z x‖^2-C ≤ B x) →
    (∀ᵐ x ∂μ, 0 ≤ inner ℝ (AD x) (horizonWrittenDualVector (fderiv ℝ z x)) ∧
      ‖AD x‖ ≤ M*‖fderiv ℝ z x‖ ∧ ‖J x‖ ≤ J₀) →
    (∀ (f : SpaceModel → ℝ) (L : NNReal), LipschitzWith L f → (∀ x, 0 ≤ f x) →
      tsupport f ⊆ closedBall 0 t →
      0 ≤ ∫ x, -inner ℝ (AD x+J x) (horizonWrittenDualVector (fderiv ℝ f x))-f x*B x ∂μ) →
    (∫ x in closedBall (0:SpaceModel) s, W x^(6*n)) ^ (3*p)⁻¹ ≤
      (((S:ℝ)^2)*A*p^4/(t-s)^2)^p⁻¹*(∫ x, W x^(2*n) ∂μ)^p⁻¹ := by
  obtain ⟨K,hK,hRad⟩ := horizon_moser_actual_radial_pair
  obtain ⟨S,hMom⟩ := horizon_moser_actual_power_to_moment
  refine ⟨K,hK,S,?_⟩
  intro z Cz CW MW hz hWLip hWb AD J B c M J₀ C hc hM hJ hC n hn s t hs hst hg μ W p A
    hMeA hMeJ hMeB hB hCoer hAcc hWeak
  obtain ⟨B₀,hB₀⟩ := hB
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let η := horizonMoserRadialCutoff (0 : SpaceModel) s t
  let U := fun y => η y*W y^n
  let ψ := fun y => η y^2*W y^(2*n)
  let Cη : NNReal := ⟨2*K/(t-s),by positivity⟩
  have hW₁ (x : SpaceModel) : 1 ≤ W x := le_add_of_nonneg_right (le_max_left _ _)
  obtain ⟨hηB,hOne,⟨L,hψLip⟩,hψ₀,hψS,⟨CU,hULip⟩,hUK,hUOff⟩ :=
    hRad W hWLip hW₁ hWb n hs hst
  have hη : Differentiable ℝ η := (horizonMoserRadialCutoff_props 0 hs hst).1.differentiable (by norm_num)
  have hηLip : LipschitzWith Cη η := lipschitzWith_of_nnnorm_fderiv_le hη (fun x => (hηB x).2.2)
  have hPlus := horizon_positive_part_lipschitz z hz
  have hPosDiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun y => max 0 (z y)) x :=
    ae_restrict_of_ae (hPlus.ae_differentiableAt (μ:=(volume : Measure SpaceModel)))
  have hEv := horizon_moser_actual_power_energy_bounded_data μ η z (2*n) hη hηLip
    (fun x => ⟨(hηB x).1,(hηB x).2.1⟩) hz hWLip hWb hPosDiff AD J B hMeA hMeJ hMeB hB₀
    hc hM hJ hCoer hAcc (hWeak ψ L hψLip hψ₀ hψS)
  obtain ⟨hIW,hIη,hID,hIZ,hEnergy⟩ := hEv
  have hDiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ η x ∧ DifferentiableAt ℝ W x ∧
      0 ≤ η x ∧ 1 ≤ W x ∧ ‖fderiv ℝ W x‖ ≤ ‖fderiv ℝ z x‖ := by
    filter_upwards [hPosDiff] with x hx
    have hDW := hx.hasFDerivAt.const_add 1
    refine ⟨hη x,hDW.differentiableAt,(hηB x).1,hW₁ x,?_⟩
    change ‖fderiv ℝ (fun y => 1+max 0 (z y)) x‖ ≤ _
    rw [hDW.fderiv,horizon_moser_pospart_fderiv hz.continuous.continuousAt hx]
    split
    · exact le_rfl
    · simp
  have hUS : tsupport U ⊆ closedBall 0 t := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hy (hUOff y h))
  have hIU : Integrable (fun x => ‖fderiv ℝ U x‖^2) μ := by
    apply memLp_one_iff_integrable.mp
    have hMu : AEStronglyMeasurable (fun x => ‖fderiv ℝ U x‖^2) μ :=
      (measurable_fderiv ℝ U).aestronglyMeasurable.norm.pow _
    refine MemLp.of_bound hMu ((CU:ℝ)^2) (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hULip) _
  apply hMom hc hJ hC hK.le η W (fun x => ‖fderiv ℝ z x‖) n hn hst hg
    ⟨CU,hULip⟩ hUK hUS hUOff hOne
    (fun x _ => ⟨(hηB x).1,(hηB x).2.1,(hηB x).2.2,hW₁ x⟩) hDiff hIU hIW hIη hID hIZ
  simpa only [Nat.cast_mul,Nat.cast_ofNat,p] using hEnergy

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_nested_step_from_log_weak