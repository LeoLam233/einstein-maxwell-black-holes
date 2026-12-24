import TOD6_HORIZON_GENERATOR_PIECEWISE_SCALAR_INCREMENT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set Filter Function
namespace EMClassification
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Screen displacement from the actual height inequality using a
constant real dual test. This holds even if the affine-time speed has
not yet been shown square integrable at the two endpoints. -/
theorem horizon_generator_actual_finite_screen_displacement_piecewise_without_speed_integrability
    (K : Finset ℝ) (u du : ℝ → ℝ) (B V : ℝ → E) {a b C c : ℝ} (hab : a < b) (hC : 0 ≤ C) (hc : 0 < c)
    (huC : ContinuousOn u (Icc a b)) (hBC : ContinuousOn B (Icc a b))
    (hu : ∀ t ∈ Ioo a b, t ∉ K → HasDerivAt u (du t) t)
    (hB : ∀ t ∈ Ioo a b, t ∉ K → HasDerivAt B (V t) t)
    (hPos : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hCap : ∀ t ∈ Icc a b, u t ≤ 2*u a)
    (hD : ∀ t ∈ Ioo a b, t ∉ K → du t ≤ C*(u t)^2-c*‖V t‖^2) :
    ‖B b-B a‖^2 ≤ ((b-a)/c)*(u a+4*C*(u a)^2*(b-a)) := by
  let d := B b-B a
  let ℓ := 2*c/(b-a)
  let Q := fun t => u t+ℓ*(innerSL ℝ d) (B t)
  have hT : 0 < b-a := sub_pos.mpr hab
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hQC : ContinuousOn Q (Icc a b) :=
    huC.add (continuousOn_const.mul ((innerSL ℝ d).continuous.comp_continuousOn hBC))
  let dQ := fun t => du t+ℓ*(innerSL ℝ d) (V t)
  have hQD (t : ℝ) (ht : t ∈ Ioo a b) (hK : t ∉ K) : HasDerivAt Q (dQ t) t :=
    (hu t ht hK).add (((innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (hB t ht hK)).const_mul ℓ)
  have hDbound (t : ℝ) (ht : t ∈ Ioo a b) (hK : t ∉ K) :
      dQ t ≤ 4*C*(u a)^2 + ℓ^2*‖d‖^2/(4*c) := by
    have hAbs := (le_abs_self ((innerSL ℝ d) (V t))).trans (abs_real_inner_le_norm d (V t))
    have hCauch := mul_le_mul_of_nonneg_left hAbs hℓ.le
    have hYoung : ℓ*(‖d‖*‖V t‖) ≤ c*‖V t‖^2 + ℓ^2*‖d‖^2/(4*c) := by
      have hY : 0 ≤ (2*c*‖V t‖-ℓ*‖d‖)^2 := sq_nonneg _
      have h' : (ℓ*(‖d‖*‖V t‖)-c*‖V t‖^2)*(4*c) ≤ ℓ^2*‖d‖^2 := by
        nlinarith only [hY]
      have h'' := (le_div_iff₀ (show 0 < 4*c by positivity)).2 h'
      linarith only [h'']
    have hTmem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hCapSq := pow_le_pow_left₀ (hPos t hTmem) (hCap t hTmem) 2
    have hCsq := mul_le_mul_of_nonneg_left hCapSq hC
    dsimp only [dQ]
    nlinarith only [hD t ht hK,hCauch,hYoung,hCsq]
  have hM := horizon_piecewise_scalar_increment_le K Q dQ _
    hab.le hQC (fun t ht hK => ⟨hQD t ht hK, hDbound t ht hK⟩)
  have hInner : (innerSL ℝ d) (B b)-(innerSL ℝ d) (B a) = ‖d‖^2 := by
    rw [← map_sub]
    exact real_inner_self_eq_norm_sq d
  have hQeq : Q b-Q a = (u b-u a)+ℓ*‖d‖^2 := by
    dsimp only [Q]
    linarith only [congrArg (fun x : ℝ => ℓ*x) hInner]
  rw [hQeq] at hM
  have hℓeq : ℓ^2/(4*c)*(b-a) = ℓ/2 := by
    dsimp [ℓ]
    field_simp
    ring
  have hBudget : (ℓ/2)*‖d‖^2 ≤ u a + 4*C*(u a)^2*(b-a) := by
    have hEqM : (4*C*(u a)^2+ℓ^2*‖d‖^2/(4*c))*(b-a) =
        4*C*(u a)^2*(b-a)+(ℓ/2)*‖d‖^2 := by
      calc
        _ = 4*C*(u a)^2*(b-a)+(ℓ^2/(4*c)*(b-a))*‖d‖^2 := by ring
        _ = _ := by rw [hℓeq]
    rw [hEqM] at hM
    have hp := hPos b (right_mem_Icc.mpr hab.le)
    linarith only [hp,hM]
  have htf : 0 ≤ (b-a)/c := div_nonneg hT.le hc.le
  have hPrice := mul_le_mul_of_nonneg_left hBudget htf
  have hUnit : (b-a)/c*(ℓ/2) = 1 := by dsimp [ℓ]; field_simp
  rw [← mul_assoc,hUnit,one_mul] at hPrice
  exact hPrice
end EMClassification
#print axioms EMClassification.horizon_generator_actual_finite_screen_displacement_piecewise_without_speed_integrability