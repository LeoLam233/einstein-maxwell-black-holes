import TOD6_HORIZON_GENERATOR_ACTUAL_TAIL_WRITTEN_CLOCK_PAIR_BUDGET
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_SPEED_AMBIENT_CLOCK
import GEODESIC_ACTUAL_CHART_CONE_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Comparison on a single cofinal original ambient chart. The
auxiliary temporal scalar is fixed at the terminal event and gives
finite variation even for an unbounded original parametrized speed. -/
theorem horizon_original_cofinal_chart_inverse_clock_budget
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (p : ℝ → (ℝ × (B × ℝ))) (v : ℝ → (ℝ × (B × ℝ)))
    (f w : ℝ → SpaceTimeModel) (I : ℝ → (ℝ × (B × ℝ)) →L[ℝ] SpaceTimeModel)
    (τ : SpaceTimeModel →L[ℝ] ℝ)
    {a b c K : ℝ} (hab : a < b) (hc : 0 < c) (hK : 0 < K)
    (hp : ContinuousOn p (Ioo a b)) (hf : ContinuousOn f (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (v t) t ∧ HasDerivAt f (w t) t)
    (hRead : ∀ t ∈ Ioo a b, I t (v t) = w t)
    (hLower : ∀ t ∈ Ioo a b, c*‖v t‖ ≤ ‖I t (v t)‖)
    (hCone : ∀ t ∈ Ioo a b, K*‖w t‖ ≤ τ (w t)) :
    let L := τ ∘ f
    Tendsto L (𝓝[Ioo a b] b) (𝓝 (L b)) ∧
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, dist (p s) (p t) ≤ (K⁻¹/c)*|L s-L t| := by
  dsimp only
  let L := τ ∘ f
  let dL := fun t => τ (w t)
  have hL : ContinuousOn L (Icc a b) := τ.continuous.comp_continuousOn hf
  have hLD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt L (dL t) t :=
    τ.hasFDerivAt.comp_hasDerivAt t (hD t ht).2
  have speed (t : ℝ) (ht : t ∈ Ioo a b) : 0 ≤ dL t ∧ ‖v t‖ ≤ (K⁻¹/c)*dL t := by
    have hPos := (mul_nonneg hK.le (norm_nonneg (w t))).trans (hCone t ht)
    have hW : ‖w t‖ ≤ K⁻¹ * dL t := by
      rw [mul_comm K⁻¹,← div_eq_mul_inv]
      exact (le_div_iff₀ hK).mpr (by simpa only [mul_comm ‖w t‖ K] using hCone t ht)
    exact ⟨hPos,horizon_actual_tube_speed_from_ambient_clock (I t) (v t) (w t)
      (hRead t ht).symm c K⁻¹ (dL t) hc (hLower t ht) hW⟩
  have hC : 0 ≤ K⁻¹/c := div_nonneg (inv_nonneg.mpr hK.le) hc.le
  apply horizon_actual_tail_written_clock_pair_budget
    (fun s => (p s).1) (fun t => (v t).1) (fun s => (p s).2.2) (fun t => (v t).2.2)
    L dL (fun s => (p s).2.1) (fun t => (v t).2.1) hC hp.fst hp.snd.fst hp.snd.snd hL
    (fun t ht => ⟨(hD t ht).1.fst,(hD t ht).1.snd.fst,
       (hD t ht).1.snd.snd,hLD t ht⟩) ?_ hab.le
  intro t ht
  obtain ⟨h0,hSpeed⟩ := speed t ht
  have h1 (z : ℝ × (B × ℝ)) : ‖z.1‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have h2 (z : ℝ × (B × ℝ)) : ‖z.2.1‖ ≤ ‖z‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h3 (z : ℝ × (B × ℝ)) : ‖z.2.2‖ ≤ ‖z‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨h0,(h1 _).trans hSpeed,(h2 _).trans hSpeed,(h3 _).trans hSpeed⟩

end
end EMClassification
#print axioms EMClassification.horizon_original_cofinal_chart_inverse_clock_budget