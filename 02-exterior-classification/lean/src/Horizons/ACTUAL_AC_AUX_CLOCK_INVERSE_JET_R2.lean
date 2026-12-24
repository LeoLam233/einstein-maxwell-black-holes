import TOD6_HORIZON_ACTUAL_AC_SAME_AUX_CLOCK_R2
import TOD6_HORIZON_GENERATOR_UNIFORM_POSITIVE_CLOCK_INVERSE_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The integral auxiliary clock of the same affine ray gives an
actual derivative at every interior time, even though the
original unit-speed trace supplied only a.e. first derivatives. -/
theorem horizon_actual_AC_auxiliary_clock_inverse_jet
    (F D τ : ℝ → ℝ) {a b : ℝ}
    (m : ℝ) (hm : 0 < m) (hF : ∀ s, HasDerivAt F (D s) s) (hM : ∀ s, m ≤ D s)
    (K : NNReal) (hLip : LipschitzOnWith K (F ∘ τ) (Icc a b))
    (hJet : ∀ᵐ s ∂volume, s ∈ Ioo a b → ∃ d v : ℝ,
      HasDerivAt τ d s ∧ HasDerivAt F v (τ s) ∧ d*v = 1)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt τ (D (τ t))⁻¹ t := by
  obtain ⟨ψ,_,_,hLeft,hD⟩ := horizon_uniform_positive_clock_inverse F D m hm hF hM
  let clock := fun s : ℝ => F (τ t) + (s - t)
  have hclock : HasDerivAt clock 1 t := by
    simpa only [clock,id_eq,sub_zero] using ((hasDerivAt_id t).sub_const t).const_add (F (τ t))
  have hclock₀ : clock t = F (τ t) := by simp [clock]
  have hEq : τ =ᶠ[𝓝 t] ψ ∘ clock := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hClock : F (τ s) = clock s := by
      rcases le_total t s with hts|hst
      · have h := horizon_actual_AC_same_auxiliary_clock F τ K hLip hJet ht hs hts
        dsimp [clock]
        linarith
      · have h := horizon_actual_AC_same_auxiliary_clock F τ K hLip hJet hs ht hst
        dsimp [clock]
        linarith
    exact (hLeft (τ s)).symm.trans (congrArg ψ hClock)
  have hMain := (hD (clock t)).scomp t hclock
  have hψτ : ψ (clock t) = τ t := (congrArg ψ hclock₀).trans (hLeft (τ t))
  rw [hψτ,one_smul] at hMain
  exact hMain.congr_of_eventuallyEq hEq

end
end EMClassification
#print axioms EMClassification.horizon_actual_AC_auxiliary_clock_inverse_jet
