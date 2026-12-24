import TOD6_HORIZON_GENERATOR_PIECEWISE_AFFINE_CLOCK_INVERSE
import TOD6_HORIZON_GENERATOR_ACTUAL_LIFT_REPARAMETRIZED_HEIGHT_R4

open Set Function
namespace EMClassification

/-- Reparametrize one and the same actual lifted path by its affine
    clock. The finite exceptions are the images of the original junctions. -/
theorem horizon_actual_piecewise_lift_affine_readback
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (κ : ℝ → ℝ) (hκ : Continuous κ) (K : Finset ℝ)
    (S dS r dr : ℝ → ℝ) (β dβ : ℝ → B)
    {a b : ℝ} (hab : a < b) (hS : ContinuousOn S (Icc a b))
    (hD : ∀ t ∈ Ioo a b, t ∉ K →
      HasDerivAt S (dS t) t ∧ HasDerivAt r (dr t) t ∧ HasDerivAt β (dβ t) t ∧ 0 < dS t) :
    let P := horizonGeneratorAffineFactor κ
    let τ := horizonGeneratorAffineClock κ ∘ S
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧
      (∀ s ∈ Icc (τ a) (τ b), ψ s ∈ Icc a b ∧ τ (ψ s) = s) ∧
      ∀ s ∈ Ioo (τ a) (τ b), s ∉ K.image τ →
        let ζ := (P (S (ψ s))*dS (ψ s))⁻¹
        let u := fun q => r (ψ q) / P (S (ψ q))
        HasDerivAt (β ∘ ψ) (ζ • dβ (ψ s)) s ∧
        HasDerivAt u ((dr (ψ s)*ζ - κ (S (ψ s))*u s)/P (S (ψ s))) s := by
  classical
  let P := horizonGeneratorAffineFactor κ
  let τ := horizonGeneratorAffineClock κ ∘ S
  let dτ := fun t => P (S t)*dS t
  have hΦ : Continuous (horizonGeneratorAffineClock κ) :=
    continuous_iff_continuousAt.mpr (fun t => (horizon_generator_affine_clock_derivative κ hκ t).continuousAt)
  have hτ : ContinuousOn τ (Icc a b) := hΦ.comp_continuousOn hS
  have hτD (t : ℝ) (ht : t ∈ Ioo a b) (hK : t ∉ K) : HasDerivAt τ (dτ t) t :=
    (horizon_generator_affine_clock_derivative κ hκ (S t)).comp t (hD t ht hK).1
  have hdτ (t : ℝ) (ht : t ∈ Ioo a b) (hK : t ∉ K) : 0 < dτ t :=
    mul_pos (horizon_generator_affine_factor_positive κ (S t)) (hD t ht hK).2.2.2
  obtain ⟨ψ,hψ,hInv,hDer⟩ := truePiecewiseTemporalParameterInverse K hab hτ hτD hdτ
  dsimp only
  refine ⟨ψ,hψ,hInv,?_⟩
  intro s hs hsK
  have hψK : ψ s ∉ K := by
    intro ht
    apply hsK
    exact Finset.mem_image.mpr ⟨ψ s,ht,(hInv s (Ioo_subset_Icc_self hs)).2⟩
  obtain ⟨hsI,hDs⟩ := hDer s hs
  have hz := hDs hψK
  obtain ⟨hDs₀,hDr,hDβ,_⟩ := hD (ψ s) hsI hψK
  refine ⟨hDβ.hasFDerivAt.comp_hasDerivAt s hz,?_⟩
  exact horizon_actual_lift_reparametrized_height_derivative κ hκ S r ψ s
    (dS (ψ s)) (dr (ψ s)) (dτ (ψ s))⁻¹ hDs₀ hDr hz
    (mul_inv_cancel₀ (hdτ (ψ s) hsI hψK).ne')

end EMClassification
#print axioms EMClassification.horizon_actual_piecewise_lift_affine_readback