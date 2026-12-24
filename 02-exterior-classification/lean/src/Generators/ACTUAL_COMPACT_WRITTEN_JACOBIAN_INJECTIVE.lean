import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_SCREEN_GRAM_BOUNDS
import TOD6_HORIZON_GENERATOR_ACTUAL_INVERSE_NORM_FROM_UNIT_MARGIN

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {P X E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- In a compact written state chart the actual tube differential
stays invertible on a common transverse radius. This is an
operator estimate at every center state of the same family, not
global injectivity or a uniform inverse chart radius assertion. -/
theorem horizon_actual_compact_written_jacobian_invertible_on_radius
    (J : X × P → E →L[ℝ] F) (hJ : Continuous J)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (a : ℝ) (ha : 0 < a)
    (h₀ : ∀ p : P, ∀ v : E, ‖v‖ = 1 → a ≤ ‖J (0,p) v‖) :
    ∃ ε > (0:ℝ), ∀ r : X, ‖r‖ < ε → ∀ p : P,
      ∃ L : E ≃L[ℝ] F, L.toContinuousLinearMap = J (r,p) ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (a/2)⁻¹ := by
  let q : X × (P × E) → ℝ := fun z => ‖J (z.1,z.2.1) z.2.2‖
  have hQ : Continuous q :=
    ((hJ.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply continuous_snd.snd).norm
  obtain ⟨ε,hε,hMargin⟩ := horizon_generator_actual_compact_screen_gram_bounds q hQ a ha h₀
  refine ⟨ε,hε,?_⟩
  intro r hr p
  let A := J (r,p)
  have hB (v : E) (hv : ‖v‖ = 1) : a/2 ≤ ‖A v‖ := hMargin r hr p v hv
  have hInj : Injective A := by
    apply (injective_iff_map_eq_zero A.toLinearMap).mpr
    intro v h
    by_contra hv
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      exact inv_mul_cancel₀ hp.ne'
    have hW := hB w hw
    have hAv : A v = 0 := h
    simp only [w,map_smul,hAv,smul_zero,norm_zero] at hW
    exact (not_le_of_gt (half_pos ha)) hW
  have hOnto : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) hdim).mp hInj
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hInj,hOnto⟩).toContinuousLinearEquiv
  refine ⟨L,?_,horizon_actual_local_inverse_norm_from_unit_margin L (a/2) (half_pos ha) hB⟩
  apply ContinuousLinearMap.ext
  intro v
  rfl

end
end EMClassification
#print axioms EMClassification.horizon_actual_compact_written_jacobian_invertible_on_radius
