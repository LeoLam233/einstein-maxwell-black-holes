import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reparametrize an actual chart curve by the inverse of its time component.
Only the interior derivative is used. The inverse is the inverse on the actual
closed interval, not an extension of the curve through a possible corner. -/
theorem actualNormalizedChartJet
    (c : ℝ → E) (τ : E →L[ℝ] ℝ) (inverse : ℝ → ℝ)
    (s : ℝ) (w : E)
    (hc : HasDerivAt c w (inverse s))
    (hτ : 0 < τ w) (hi : HasDerivAt inverse (τ w)⁻¹ s) :
    HasDerivAt (c ∘ inverse) ((τ w)⁻¹ • w) s ∧
      τ ((τ w)⁻¹ • w) = 1 := by
  refine ⟨hc.scomp s hi, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hτ)]

theorem actualChartTimeJet
    (c : ℝ → E) (τ : E →L[ℝ] ℝ) (s : ℝ) (w : E)
    (hc : HasDerivAt c w s) : HasDerivAt (τ ∘ c) (τ w) s :=
  τ.hasFDerivAt.comp_hasDerivAt s hc

end EMClassification

open Filter Set
open scoped Topology

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior differentiability point, the actual incoming secants
eventually lie in every preassigned open neighborhood of the velocity. -/
theorem actualIncomingChordDirection
    (c : ℝ → E) (a : ℝ) (w : E)
    (hd : HasDerivAt c w a) (U : Set E) (hU : IsOpen U) (hw : w ∈ U) :
    ∀ᶠ t in 𝓝[<] a, slope c a t ∈ U := by
  have hle : 𝓝[<] a ≤ 𝓝[≠] a := by
    apply nhdsWithin_mono
    intro t ht
    exact ne_of_lt ht
  exact (hd.tendsto_slope.mono_left hle) (hU.mem_nhds hw)

end EMClassification

namespace EMClassification

/-- Uniform finite-coordinate price for an actual metric close to its
central Lorentz-frame matrix. No prior bound on the normalized velocity. -/
theorem normalizedLorentzFrame_spatialSquareBound
    (S q η : ℝ) (hS : 0 ≤ S) (hη : η ≤ 1 / 4)
    (hq : q ≤ 0) (herr : -η * (1 + S) ≤ q - (-1 + S)) :
    S ≤ 2 := by
  have hmul := mul_le_mul_of_nonneg_right hη (show 0 ≤ 1 + S by linarith)
  nlinarith only [herr, hq, hmul]

/-- Pairing with the constant unit time vector has a fixed negative margin
once the one-row coordinate error is paid on the bounded normalized cone. -/
theorem normalizedLorentzFrame_timePairBound
    (S b η wnorm : ℝ) (hS : S ≤ 2)
    (_hη₀ : 0 ≤ η) (hη : η ≤ 1 / 4) (hW : 0 ≤ wnorm)
    (hnorm : wnorm ^ 2 = 1 + S) (herr : b - (-1) ≤ η * wnorm) :
    b ≤ -(1 / 2) := by
  have h2 : wnorm ≤ 2 := by
    by_contra! h
    nlinarith only [hnorm, hS, h, sq_nonneg (wnorm - 2)]
  have hu := mul_le_mul_of_nonneg_right hη hW
  nlinarith only [herr, hu, h2]

end EMClassification

open scoped BigOperators

namespace EMClassification

/-- A uniform per-entry chart bound, evaluated on arbitrary genuine
coordinate vectors. For the four-dimensional chart the factor is sixteen. -/
theorem chronologyCoefficientPairingBound
    {n : ℕ} (A : Fin n → Fin n → ℝ) (u v : Fin n → ℝ)
    (δ U V : ℝ) (hδ : 0 ≤ δ) (hU : 0 ≤ U)
    (hA : ∀ i j, |A i j| ≤ δ) (hu : ∀ i, |u i| ≤ U)
    (hv : ∀ j, |v j| ≤ V) :
    |∑ i, ∑ j, A i j * u i * v j| ≤ (n : ℝ) * ((n : ℝ) * (δ * U * V)) := by
  calc
    _ ≤ ∑ i, |∑ j, A i j * u i * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, δ * U * V := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hA i j) (hu i) (abs_nonneg _) hδ)
        (hv j) (abs_nonneg _) (mul_nonneg hδ hU)
    _ = _ := by simp [nsmul_eq_mul]

end EMClassification

namespace EMClassification

/-- The genuine squared norm of the tilted velocity is bounded using
the coefficient-change loss and the linear inward gain. The original
curve need not have a lower timelike margin or a limiting endpoint jet. -/
theorem chronologyPastShift_strict
    (δ M K qold qshift b a qtilt : ℝ)
    (hδ : 0 < δ) (hK : 0 < K) (hMK : M < K)
    (hold : qold ≤ 0) (hshift : qshift - qold ≤ M * δ)
    (hpair : b ≤ -(1/2)) (he : a ≤ 0)
    (heval : qtilt = qshift + 2*(K*δ)*b + (K*δ)^2*a) :
    qtilt < 0 := by
  have hcross := mul_le_mul_of_nonneg_left hpair
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg hK.le hδ.le))
  have hsq := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (K*δ)) he
  have hgain := mul_lt_mul_of_pos_right hMK hδ
  nlinarith only [hcross, hsq, hgain, hold, hshift, heval]

end EMClassification

namespace EMClassification

noncomputable def chronologyPastShift (ε K s₀ : ℝ) (s : ℝ) : ℝ :=
  -ε * Real.exp (-K * (s-s₀))

theorem chronologyPastShift_hasDerivAt (ε K s₀ s : ℝ) :
    HasDerivAt (chronologyPastShift ε K s₀)
      (K * (-chronologyPastShift ε K s₀ s)) s := by
  have ha := ((hasDerivAt_id s).sub_const s₀).const_mul (-K)
  have hb := ha.exp.const_mul (-ε)
  change HasDerivAt (chronologyPastShift ε K s₀)
    (-ε * (Real.exp (-K * (s-s₀)) * (-K * 1))) s at hb
  convert hb using 1
  unfold chronologyPastShift
  ring

theorem chronologyPastShift_neg (ε K s₀ s : ℝ) (hε : 0 < ε) :
    chronologyPastShift ε K s₀ s < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos hε) (Real.exp_pos _)

theorem chronologyPastShift_abs_le (ε K s₀ s : ℝ)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hs : s₀ ≤ s) :
    |chronologyPastShift ε K s₀ s| ≤ ε := by
  have hx : -K * (s-s₀) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sub_nonneg.mpr hs)
  have hexp : Real.exp (-K * (s-s₀)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hx
  unfold chronologyPastShift
  rw [abs_mul, abs_neg, abs_of_nonneg hε, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hε

theorem chronologyActualShiftedChartJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ → E) (e w : E) (ε K s₀ s : ℝ) (hc : HasDerivAt c w s) :
    HasDerivAt (fun t => c t + chronologyPastShift ε K s₀ t • e)
      (w + (K * (-chronologyPastShift ε K s₀ s)) • e) s :=
  hc.add ((chronologyPastShift_hasDerivAt ε K s₀ s).smul_const e)

end EMClassification

#print axioms EMClassification.actualNormalizedChartJet
#print axioms EMClassification.actualChartTimeJet
#print axioms EMClassification.actualIncomingChordDirection
#print axioms EMClassification.normalizedLorentzFrame_spatialSquareBound
#print axioms EMClassification.normalizedLorentzFrame_timePairBound
#print axioms EMClassification.chronologyCoefficientPairingBound
#print axioms EMClassification.chronologyPastShift_strict
#print axioms EMClassification.chronologyPastShift_hasDerivAt
#print axioms EMClassification.chronologyPastShift_neg
#print axioms EMClassification.chronologyPastShift_abs_le
#print axioms EMClassification.chronologyActualShiftedChartJet
