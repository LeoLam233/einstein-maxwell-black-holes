import TOD6_HORIZON_ACTUAL_NORMALIZED_LOG_AC_CONSTANT_R4
import Mathlib.Analysis.Calculus.Deriv.Comp

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- An auxiliary-arclength curve recovered on the same affine
ray has precisely the inverse of the original affine length
clock. The rough curve is used only through its a.e. chain rule. -/
theorem horizon_actual_AC_same_auxiliary_clock
    (F τ : ℝ → ℝ) {a b : ℝ}
    (K : NNReal) (hLip : LipschitzOnWith K (F ∘ τ) (Icc a b))
    (hJet : ∀ᵐ s ∂volume, s ∈ Ioo a b → ∃ d v : ℝ,
      HasDerivAt τ d s ∧ HasDerivAt F v (τ s) ∧ d*v = 1)
    {p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hPQ : p ≤ q) :
    F (τ q) - F (τ p) = q - p := by
  let f := fun x => F (τ x) - x
  have hT : LipschitzOnWith (K+1) f (Icc a b) :=
    hLip.sub LipschitzWith.id.lipschitzOnWith
  have hL : LipschitzOnWith (K+1) f (uIcc p q) := by
    rw [uIcc_of_le hPQ]
    exact hT.mono (Icc_subset_Icc hp.1.le hq.2.le)
  have hD : ∀ᵐ s ∂volume.restrict (Ioc p q), HasDerivAt f 0 s := by
    filter_upwards [ae_restrict_of_ae hJet,ae_restrict_mem measurableSet_Ioc] with s hJ hs
    obtain ⟨d,v,hd,hv,he⟩ := hJ ⟨hp.1.trans hs.1,hs.2.trans_lt hq.2⟩
    have h := (hv.scomp s hd).sub (hasDerivAt_id s)
    change HasDerivAt f (d*v-1) s at h
    rwa [he,sub_self] at h
  have h := horizon_actual_ac_scalar_derivative_zero f hPQ hL.absolutelyContinuousOnInterval hD
  dsimp only [f] at h
  linarith

end
end EMClassification
#print axioms EMClassification.horizon_actual_AC_same_auxiliary_clock
