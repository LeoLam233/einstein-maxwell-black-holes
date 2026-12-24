import TOD6_HORIZON_GENERATOR_ACTUAL_SCREEN_ODE_LOCAL
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Metric
open scoped Topology ContDiff
namespace EMClassification

/-- The time component of the native local autonomous solve is exactly
    affine time. Shrink the germ inside the actual lifted slice graph. -/
theorem horizon_actual_local_slice_screen_ode_with_clock
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (h : ℝ × B → ℝ) (e b : B) (t₀ : ℝ)
    (hh : ContDiffAt ℝ 1 h (t₀,b))
    (U : Set (ℝ × B)) (hU : IsOpen U) (hbU : (t₀,b) ∈ U) :
    ∃ β : ℝ → B, β t₀ = b ∧
      ∃ δ > 0, ∀ t ∈ Ioo (t₀-δ) (t₀+δ),
        (t,β t) ∈ U ∧ HasDerivAt β ((-h (t,β t)) • e) t := by
  obtain ⟨y,hy,δ,hδ,hD⟩ := horizon_actual_screen_ode_local_existence h e b t₀ hh
  let I := Ioo (t₀-δ) (t₀+δ)
  have ht₀ : t₀ ∈ I := ⟨by linarith,by linarith⟩
  let T := fun t => (y t).1
  have hTD (t : ℝ) (ht : t ∈ I) : HasDerivAt T 1 t := (hD t ht).fst
  have hTC : ContinuousOn T I := fun t ht => (hTD t ht).continuousAt.continuousWithinAt
  have hIncr (v w : ℝ) (hv : v ∈ I) (hw : w ∈ I) (hvw : v < w) :
      T w - T v = w-v := by
    have hSub : Icc v w ⊆ I := fun z hz => ⟨hv.1.trans_le hz.1,hz.2.trans_lt hw.2⟩
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope T (fun _ => 1) hvw
      (hTC.mono hSub) (fun z hz => hTD z (hSub (Ioo_subset_Icc_self hz)))
    have he := (eq_div_iff (sub_ne_zero.mpr hvw.ne')).mp h
    simpa only [one_mul] using he.symm
  have hc : ∀ t ∈ I, T t = t := by
    intro t ht
    have h0 : T t₀ = t₀ := congrArg Prod.fst hy
    rcases lt_trichotomy t t₀ with hl|rfl|hr
    · have H := hIncr t t₀ ht ht₀ hl
      linarith
    · exact h0
    · have H := hIncr t₀ t ht₀ ht hr
      linarith
  let β := fun t => (y t).2
  have hβ : β t₀ = b := congrArg Prod.snd hy
  have hyU : y ⁻¹' U ∈ 𝓝 t₀ := by
    apply (hD t₀ ht₀).continuousAt.preimage_mem_nhds
    exact hU.mem_nhds (hy.symm ▸ hbU)
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.mp hyU
  refine ⟨β,hβ,min ρ δ,lt_min hρ hδ,?_⟩
  intro t ht
  have htI : t ∈ I := ⟨(by have := min_le_right ρ δ; linarith [ht.1]),
    (by have := min_le_right ρ δ; linarith [ht.2])⟩
  have hty : (t,β t) = y t := Prod.ext (hc t htI).symm rfl
  have hBall : t ∈ ball t₀ ρ := by
    change |t-t₀| < ρ
    exact abs_lt.mpr ⟨by have := min_le_left ρ δ; linarith [ht.1],
      by have := min_le_left ρ δ; linarith [ht.2]⟩
  rw [hty]
  exact ⟨hρU hBall,(hD t htI).snd⟩

end EMClassification
#print axioms EMClassification.horizon_actual_local_slice_screen_ode_with_clock