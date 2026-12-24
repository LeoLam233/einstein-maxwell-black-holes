import TOD6_HORIZON_ACTUAL_NORMALIZED_LOG_AC_CONSTANT_R4
import TOD6_HORIZON_ACTUAL_NORMALIZED_LOG_LIPSCHITZ_R4
import TOD6_HORIZON_ACTUAL_WRITTEN_LOG_RADIAL_AC_R5

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The same physically oriented radial direction agrees for any
two times strictly inside a genuine interval. The proof uses the
original a.e. derivative on each intervening segment. -/
theorem horizon_AC_radial_directions_match
    {a b : ℝ} (u : ℝ → SpaceTimeModel) (L : SpaceTimeModel →L[ℝ] ℝ)
    (K : NNReal) (hLip : LipschitzOnWith K u (Icc a b))
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hClk : ∀ s ∈ Icc a b, m ≤ L (u s))
    (hBd : ∀ s ∈ Icc a b, ‖u s‖ ≤ M)
    (hRad : ∀ᵐ s ∂volume, s ∈ Ioo a b → ∃ c : ℝ, 0 < c ∧ HasDerivAt u (c • u s) s)
    {p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hPQ : p ≤ q) :
    (L (u q))⁻¹ • u q = (L (u p))⁻¹ • u p := by
  let f := fun s => (L (u s))⁻¹ • u s
  obtain ⟨N,hK⟩ := horizon_actual_normalized_log_lipschitz u (Icc a b) L K hLip m M hm hM hClk hBd
  have hF : LipschitzOnWith N f (uIcc p q) := by
    rw [uIcc_of_le hPQ]
    exact hK.mono (Icc_subset_Icc hp.1.le hq.2.le)
  apply horizon_actual_normalized_log_ac_constant f hPQ hF
  filter_upwards [ae_restrict_of_ae hRad,ae_restrict_mem measurableSet_Ioc] with s hR hs
  have hsI : s ∈ Ioo a b := ⟨hp.1.trans hs.1,hs.2.trans_lt hq.2⟩
  obtain ⟨c,_,hD⟩ := hR hsI
  exact horizon_actual_normalized_log_zero_derivative L u s c hD
    (hm.trans_le (hClk s (Ioo_subset_Icc_self hsI))).ne'

end
end EMClassification
#print axioms EMClassification.horizon_AC_radial_directions_match
