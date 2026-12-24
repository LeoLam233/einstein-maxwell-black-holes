import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Function MeasureTheory Metric
open scoped Topology Interval
namespace EMClassification.Tod4
noncomputable section

/-- The integral of the same auxiliary length density reparametrizes
the whole half-line, without promoting a lower speed bound to unit
speed. The real extension on negative times is used only to obtain one
global inverse; the original half-line is preserved exactly. -/
theorem actualS1_positive_ae_density_has_exact_biLipschitz_arclength_clock
    (ρ : ℝ→ℝ) (c C : ℝ) (c0 : 0<c) (C0 : 0≤C)
    (integrable : ∀ a b,IntervalIntegrable ρ volume a b)
    (bounds : ∀ᵐ s ∂(volume : Measure ℝ),c≤ρ s ∧ ρ s≤C) :
    let F := fun t=>∫ s in (0:ℝ)..t,ρ s
    F 0=0 ∧ StrictMono F ∧ LipschitzWith ⟨C,C0⟩ F ∧
    (∀ a b, a≤b→F b-F a=∫ s in a..b,ρ s) ∧
    ∃ ψ : ℝ→ℝ,LipschitzWith ⟨c⁻¹,inv_nonneg.mpr c0.le⟩ ψ ∧
      (∀ t,ψ (F t)=t) ∧ (∀ t,F (ψ t)=t) ∧
      (∀ t,0≤ψ t↔0≤t) := by
  intro F
  have F0 : F 0=0 := intervalIntegral.integral_same
  have exactDiff (a b : ℝ) :
      F b-F a=∫ s in a..b,ρ s := by
    have P := intervalIntegral.integral_add_adjacent_intervals (integrable 0 a) (integrable a b)
    change F a+(∫ s in a..b,ρ s)=F b at P
    linarith only [P]
  have low (a b : ℝ) (ab : a≤b) : c*(b-a)≤F b-F a := by
    rw [exactDiff]
    have P := intervalIntegral.integral_mono_ae ab intervalIntegrable_const
      (integrable a b) (bounds.mono fun _ H=>H.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm c] using P
  have high (a b : ℝ) (ab : a≤b) : F b-F a≤C*(b-a) := by
    rw [exactDiff]
    have P := intervalIntegral.integral_mono_ae ab (integrable a b) intervalIntegrable_const
      (bounds.mono fun _ H=>H.2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm C] using P
  have SM : StrictMono F := fun a b ab=>sub_pos.mp
    ((mul_pos c0 (sub_pos.mpr ab)).trans_le (low a b ab.le))
  have price (a b : ℝ) (ab : a≤b) : dist (F b) (F a)≤C*dist b a := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (SM.monotone ab)),
      abs_of_nonneg (sub_nonneg.mpr ab)]
    exact high a b ab
  have FL : LipschitzWith ⟨C,C0⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (F a) (F b)≤C*dist a b
    rcases le_total b a with B|A
    · exact price b a B
    · simpa only [dist_comm] using price a b A
  have Fsurj : Surjective F := by
    intro y
    let A := (|y|+1)/c
    have A0 : 0<A := by dsimp only [A]; positivity
    have hA : c*A=|y|+1 := by dsimp only [A]; field_simp [c0.ne']
    have l := low (-A) 0 (neg_nonpos.mpr A0.le)
    have h := low 0 A A0.le
    rw [sub_neg_eq_add,zero_add,hA,F0] at l
    rw [sub_zero,hA,F0] at h
    have Y : y∈Icc (F (-A)) (F A) := ⟨by linarith only [l,neg_abs_le y],
      by linarith only [h,le_abs_self y]⟩
    obtain ⟨u,_,E⟩ := intermediate_value_Icc (neg_le_self A0.le) FL.continuous.continuousOn Y
    exact ⟨u,E⟩
  choose ψ hr using Fsurj
  have hl (t : ℝ) : ψ (F t)=t := SM.injective (hr (F t))
  have invPrice (a b : ℝ) (ab : a≤b) (h : ψ a≤ψ b) :
      dist (ψ b) (ψ a)≤c⁻¹*dist b a := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ab),←div_eq_inv_mul]
    have P := low (ψ a) (ψ b) h
    rw [hr,hr] at P
    exact (le_div_iff₀ c0).mpr (by simpa only [mul_comm] using P)
  have ordered (a b : ℝ) (ab : a≤b) : ψ a≤ψ b := by
    have h : F (ψ a)≤F (ψ b) := by rw [hr,hr]; exact ab
    exact SM.le_iff_le.mp h
  have IL : LipschitzWith ⟨c⁻¹,inv_nonneg.mpr c0.le⟩ ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (ψ a) (ψ b)≤c⁻¹*dist a b
    rcases le_total b a with B|A
    · exact invPrice b a B (ordered b a B)
    · simpa only [dist_comm] using invPrice a b A (ordered a b A)
  have S (t : ℝ) : 0≤ψ t↔0≤t := by
    rw [←SM.le_iff_le,F0,hr]
  exact ⟨F0,SM,FL,fun a b _=>exactDiff a b,ψ,IL,hl,hr,S⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_positive_ae_density_has_exact_biLipschitz_arclength_clock
