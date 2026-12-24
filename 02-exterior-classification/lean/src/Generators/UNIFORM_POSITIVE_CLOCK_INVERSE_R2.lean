import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Function
open scoped Topology
namespace EMClassification

theorem horizon_uniform_positive_clock_secant
    (F D : ℝ → ℝ) (c : ℝ) (hD : ∀ t, HasDerivAt F (D t) t)
    (hc : ∀ t, c ≤ D t) {a b : ℝ} (hab : a ≤ b) :
    c*(b-a) ≤ F b-F a := by
  rcases hab.lt_or_eq with hlt|rfl
  · have hC : Continuous F := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope F D hlt hC.continuousOn (fun t _ => hD t)
    have h := mul_le_mul_of_nonneg_right (hc t) (sub_nonneg.mpr hlt.le)
    rwa [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp ht] at h
  · simp

/-- A complete old generator time can be changed by a clock with
    a positive uniform derivative without losing either time end. -/
theorem horizon_uniform_positive_clock_inverse
    (F D : ℝ → ℝ) (c : ℝ) (hC : 0 < c)
    (hD : ∀ t, HasDerivAt F (D t) t) (hc : ∀ t, c ≤ D t) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ s, F (ψ s) = s) ∧
      (∀ t, ψ (F t) = t) ∧ ∀ s, HasDerivAt ψ (D (ψ s))⁻¹ s := by
  have hsec : ∀ {a b : ℝ}, a ≤ b → c*(b-a) ≤ F b-F a :=
    fun {a b} h => horizon_uniform_positive_clock_secant F D c hD hc (a:=a) (b:=b) h
  have hmon : StrictMono F := by
    intro a b hab
    exact sub_pos.mp ((mul_pos hC (sub_pos.mpr hab)).trans_le (hsec hab.le))
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hSurj : Function.Surjective F := by
    intro r
    let A := (|r-F 0|+1)/c
    have hA : 0 < A := by dsimp [A]; positivity
    have hAeq : c*A = |r-F 0|+1 := by
      dsimp only [A]
      field_simp [hC.ne']
    have hlo := hsec (a:= -A) (b:=0) (neg_nonpos.mpr hA.le)
    have hhi := hsec (a:=0) (b:=A) hA.le
    rw [sub_neg_eq_add,zero_add,hAeq] at hlo
    rw [sub_zero,hAeq] at hhi
    have he : r ∈ Icc (F (-A)) (F A) := by
      exact ⟨by linarith only [hlo,neg_abs_le (r-F 0)],by linarith only [hhi,le_abs_self (r-F 0)]⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self hA.le) hf.continuousOn he
    exact ⟨x,hx⟩
  choose ψ hψ using hSurj
  have hi (t : ℝ) : ψ (F t) = t := hmon.injective (hψ (F t))
  have hDist (s r : ℝ) : dist (ψ s) (ψ r) ≤ c⁻¹ * dist s r := by
    have hSide (x y : ℝ) (hxy : ψ x ≤ ψ y) :
        dist (ψ x) (ψ y) ≤ c⁻¹ * dist x y := by
      have hx : x ≤ y := by simpa only [hψ] using hmon.monotone hxy
      have H := hsec hxy
      simp only [hψ] at H
      simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy),
        abs_of_nonpos (sub_nonpos.mpr hx),neg_sub]
      calc
        _ ≤ (y-x)/c := (le_div_iff₀ hC).mpr (by rwa [mul_comm])
        _ = _ := by ring
    rcases le_total (ψ s) (ψ r) with h|h
    · exact hSide s r h
    · rw [dist_comm (ψ s),dist_comm s]
      exact hSide r s h
  let L : NNReal := ⟨c⁻¹,inv_nonneg.mpr hC.le⟩
  have hLip : LipschitzWith L ψ := LipschitzWith.of_dist_le_mul fun s r => hDist s r
  refine ⟨ψ,hLip.continuous,hψ,hi,fun s => ?_⟩
  exact HasDerivAt.of_local_left_inverse hLip.continuous.continuousAt (hD (ψ s))
    (hC.trans_le (hc (ψ s))).ne' (Eventually.of_forall hψ)

end EMClassification
#print axioms EMClassification.horizon_uniform_positive_clock_secant
#print axioms EMClassification.horizon_uniform_positive_clock_inverse