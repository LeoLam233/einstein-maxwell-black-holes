import TOD6_HORIZON_GENERATOR_AFFINE_CLOCK_INVERSE_RANGE
import TOD6_HORIZON_GENERATOR_ACTUAL_PIECEWISE_PARTIAL_LIFT_WALL_BOUNDS
import TOD6_HORIZON_GENERATOR_ACTUAL_PIECEWISE_AFFINE_READBACK_R2
import TOD6_HORIZON_GENERATOR_FINITE_CLOCK_FACTOR_CAP_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The two finite-wall bounds are derived from a partially lifted
actual path in its original parameter. Its affine time is inverted
only on the fixed prefix; the finitely many joins incur no measure
or speed-integrability assumption. -/
theorem horizon_generator_piecewise_original_parameter_all_wall_prices
    (κ : ℝ → ℝ) (hκ : Continuous κ) (K C c T rb rr : ℝ)
    (hK : 0 ≤ K) (hκBound : ∀ s ≥ (0:ℝ), κ s ≤ K)
    (hC : 0 ≤ C) (hc : 0 < c) (hT : 0 < T) (hrb : 0 < rb) (hrr : 0 < rr)
    (hTmax : ∀ s ≥ (0:ℝ), horizonGeneratorAffineClock κ s ≤ T) :
    ∃ r₀ > 0, r₀ < rr/2 ∧ ∀ (J : Finset ℝ) (S dS r dr : ℝ → ℝ) (β dβ : ℝ → B) (t : ℝ),
      0 < t → S 0 = 0 → r 0 = r₀ → β 0 = 0 →
      ContinuousOn S (Icc 0 t) → ContinuousOn r (Icc 0 t) →
      ContinuousOn β (Icc 0 t) → (∀ s ∈ Icc 0 t, 0 < r s) →
      (∀ s ∈ Ioo 0 t, s ∉ J →
        HasDerivAt S (dS s) s ∧ HasDerivAt r (dr s) s ∧ HasDerivAt β (dβ s) s ∧ 0 < dS s) →
      (∀ s ∈ Ioo 0 t, s ∉ J →
        let P := horizonGeneratorAffineFactor κ (S s)
        let ζ := (P*dS s)⁻¹
        let u := r s/P
        (dr s*ζ - κ (S s)*u)/P ≤ C*u^2-c*‖ζ • dβ s‖^2) →
      ‖β t‖ < rb/2 ∧ r t < rr/2 := by
  let M := 1+K*T
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨r₀,hr₀,hWall⟩ := horizon_actual_piecewise_partial_lift_wall_bounds
    (B:=B) C T M c rr rb hC hT hM hc hrr hrb
  have hM₀ : 1 ≤ M := by
    dsimp only [M]
    linarith only [mul_nonneg hK hT.le]
  have hSmall : r₀ < rr/2 := by
    have h := hWall (0,(0,r₀)) ∅ (fun _ => 1) (fun _ => r₀) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) 0 le_rfl hT.le rfl rfl (fun _ _ => hM₀)
      continuousOn_const
      (fun u hu _ => (not_lt_of_ge hu.2.le hu.1).elim)
      (fun _ _ => hr₀) continuousOn_const
      (fun u hu _ => (not_lt_of_ge hu.2.le hu.1).elim)
      (fun u hu _ => (not_lt_of_ge hu.2.le hu.1).elim)
      rfl (one_mul r₀).symm
    exact h.2
  refine ⟨r₀,hr₀,hSmall,?_⟩
  intro J S dS r dr β dβ t ht hS₀ hr₀' hβ₀ hS hr hβ hrpos hD hI
  let P := horizonGeneratorAffineFactor κ
  let Φ := horizonGeneratorAffineClock κ
  let θ := Φ ∘ S
  have hP : Continuous P := continuous_iff_continuousAt.mpr
    (fun s => (horizon_generator_affine_factor_derivative κ hκ s).continuousAt)
  have hΦ : Continuous Φ := continuous_iff_continuousAt.mpr
    (fun s => (horizon_generator_affine_clock_derivative κ hκ s).continuousAt)
  have hθ₀ : θ 0 = 0 := by simp only [θ,comp_apply,hS₀,Φ,horizonGeneratorAffineClock,
    intervalIntegral.integral_same]
  have hMono : StrictMonoOn S (Icc (0:ℝ) t) := by
    intro a ha b hb hab
    exact horizon_piecewise_affine_clock_strictly_mono J S dS hab
      (hS.mono (Icc_subset_Icc ha.1 hb.2))
      (fun s hs hJ => ⟨(hD s ⟨ha.1.trans_lt hs.1,hs.2.trans_le hb.2⟩ hJ).1,
        (hD s ⟨ha.1.trans_lt hs.1,hs.2.trans_le hb.2⟩ hJ).2.2.2⟩)
  have hθM : StrictMonoOn θ (Icc (0:ℝ) t) :=
    fun _ ha _ hb hab => (horizon_generator_affine_clock_strict_mono κ hκ) (hMono ha hb hab)
  have hSpos (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : 0 ≤ S s := by
    rw [← hS₀]
    exact hMono.monotoneOn ⟨le_rfl,ht.le⟩ hs hs.1
  have hθt : 0 < θ t := by
    simpa only [hθ₀] using hθM ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
  obtain ⟨ψ,hψ,hInv0,hV⟩ := horizon_actual_piecewise_lift_affine_readback κ hκ J
    S dS r dr β dβ ht hS hD
  have hInv (s : ℝ) (hs : s ∈ Icc (0:ℝ) (θ t)) : ψ s ∈ Icc (0:ℝ) t ∧ θ (ψ s) = s :=
    hInv0 s (by change s ∈ Icc (θ 0) (θ t); rwa [hθ₀])
  have hp₀ : ψ 0 = 0 := hθM.injOn (hInv 0 ⟨le_rfl,hθt.le⟩).1 ⟨le_rfl,ht.le⟩
    ((hInv 0 ⟨le_rfl,hθt.le⟩).2.trans hθ₀.symm)
  have hp₁ : ψ (θ t) = t := hθM.injOn (hInv _ ⟨hθt.le,le_rfl⟩).1 ⟨ht.le,le_rfl⟩
    (hInv _ ⟨hθt.le,le_rfl⟩).2
  let ζ := fun s => (P (S (ψ s))*dS (ψ s))⁻¹
  let U := fun s => r (ψ s)/P (S (ψ s))
  let dU := fun s => (dr (ψ s)*ζ s - κ (S (ψ s))*U s)/P (S (ψ s))
  let dB := fun s => ζ s • dβ (ψ s)
  let PI := fun s => P (S (ψ s))
  have HP : ∀ s ∈ Icc (0:ℝ) (θ t), PI s ≤ M := by
    intro s hs
    have hpS := hSpos (ψ s) (hInv s hs).1
    exact horizon_generator_finite_clock_factor_uniform κ hκ (S (ψ s)) K T hpS hK
      (fun u hu => hκBound u hu.1) (hTmax _ hpS)
  have hψr : MapsTo ψ (Icc (0:ℝ) (θ t)) (Icc (0:ℝ) t) := fun s hs => (hInv s hs).1
  have hCU : ContinuousOn U (Icc 0 (θ t)) :=
    (hr.comp hψ.continuousOn hψr).div ((hP.comp_continuousOn hS).comp hψ.continuousOn hψr)
      (fun s _ => (horizon_generator_affine_factor_positive κ (S (ψ s))).ne')
  have hDC (s : ℝ) (hs : s ∈ Ioo (0:ℝ) (θ t)) (hJ : s ∉ J.image θ) :
      HasDerivAt (β ∘ ψ) (dB s) s ∧ HasDerivAt U (dU s) s :=
    hV s (by change s ∈ Ioo (θ 0) (θ t); rwa [hθ₀]) hJ
  have hBI (s : ℝ) (hs : s ∈ Ioo (0:ℝ) (θ t)) (hJ : s ∉ J.image θ) :
      dU s ≤ C*(U s)^2-c*‖dB s‖^2 := by
    have hψJ : ψ s ∉ J := fun h => hJ (Finset.mem_image.mpr
      ⟨ψ s,h,(hInv s (Ioo_subset_Icc_self hs)).2⟩)
    have hψs := (hInv s (Ioo_subset_Icc_self hs)).1
    have hψio : ψ s ∈ Ioo (0:ℝ) t := by
      constructor
      · apply lt_of_le_of_ne hψs.1
        intro he
        have hq : θ 0 = s := by rw [he]; exact (hInv s (Ioo_subset_Icc_self hs)).2
        exact hs.1.ne (hθ₀.symm.trans hq)
      · exact lt_of_le_of_ne hψs.2 (fun he => hs.2.ne (by
          rw [← (hInv s (Ioo_subset_Icc_self hs)).2,he]))
    exact hI (ψ s) hψio hψJ
  have hU₀ : U 0 = r₀ := by
    simp only [U,hp₀,hS₀,hr₀',P,horizonGeneratorAffineFactor,intervalIntegral.integral_same,
      Real.exp_zero,div_one]
  have hQ₁ : β t = (β ∘ ψ) (θ t) := by rw [comp_apply,hp₁]
  have hQ₂ : r t = PI (θ t)*U (θ t) := by
    simp only [PI,U,hp₁]
    exact (mul_div_cancel₀ (r t) (horizon_generator_affine_factor_positive κ (S t)).ne').symm
  exact hWall (S t,(β t,r t)) (J.image θ) PI U dU (β ∘ ψ) dB (θ t)
    hθt.le (hTmax _ (hSpos _ ⟨ht.le,le_rfl⟩)) hU₀
    (by simpa only [comp_apply,hp₀] using hβ₀) HP (hβ.comp hψ.continuousOn hψr)
    (fun s hs hJ => (hDC s hs hJ).1)
    (fun s hs => div_pos (hrpos _ (hψr hs)) (horizon_generator_affine_factor_positive κ _))
    hCU (fun s hs hJ => (hDC s hs hJ).2) hBI hQ₁ hQ₂

end
end EMClassification
#print axioms EMClassification.horizon_generator_piecewise_original_parameter_all_wall_prices