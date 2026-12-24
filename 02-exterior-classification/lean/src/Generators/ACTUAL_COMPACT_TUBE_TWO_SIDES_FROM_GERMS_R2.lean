import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_INWARD_SIGN_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Uniform physical side for the actual tube, supplied by local
germs around every limiting frame, not assuming a global signed
defining chart beyond the common width. -/
theorem horizon_actual_compact_tube_two_sides_from_local_sign
    {M P : Type*} [TopologicalSpace M] [TopologicalSpace P] [CompactSpace P]
    (Ψ : ℝ × P → M) (D : Set M) (f d : ℝ × P → ℝ)
    (hSide : ∀ p : P, ∀ᶠ q in 𝓝 ((0:ℝ),p), Ψ q ∈ D ↔ f q < 0)
    (h0 : ∀ p, f (0,p) = 0)
    (hNeg : ∀ p, d (0,p) < 0)
    (hCont : ∀ p, ContinuousAt d (0,p))
    (R : ℝ) (hR : 0 < R)
    (hd : ∀ p r, |r| < R → HasDerivAt (fun t => f (t,p)) (d (r,p)) r) :
    ∃ ε > (0:ℝ), ∀ p r, |r| < ε → (Ψ (r,p) ∈ D ↔ 0 < r) := by
  let G : Set (ℝ × P) := {q | Ψ q ∈ D ↔ f q < 0}
  have hG (p : P) : ((0:ℝ),p) ∈ interior G := mem_interior_iff_mem_nhds.mpr (hSide p)
  obtain ⟨ρ,hρ,hGρ⟩ :=
    horizon_generator_compact_frame_common_open_radius (interior G) isOpen_interior hG
  obtain ⟨ε,hε,hεPos⟩ := horizon_generator_compact_inward_ray_sign f d h0 hNeg hCont R hR hd
  let F := fun q : ℝ × P => -f (-q.1,q.2)
  let D' := fun q : ℝ × P => d (-q.1,q.2)
  have hF0 (p : P) : F (0,p) = 0 := by simp only [F,neg_zero,h0]
  have hD0 (p : P) : D' (0,p) < 0 := by simpa only [D',neg_zero] using hNeg p
  have hD' (p : P) : ContinuousAt D' (0,p) := by
    have h1 : ContinuousAt (fun q : ℝ × P => (-q.1,q.2)) (0,p) :=
      (continuous_fst.neg.prodMk continuous_snd).continuousAt
    exact (hCont p).comp_of_eq h1 (by simp)
  have hDer (p r) (hr : |r| < R) : HasDerivAt (fun t => F (t,p)) (D' (r,p)) r := by
    have H := ((hd p (-r) (by rwa [abs_neg])).comp r (hasDerivAt_id' r).neg).neg
    have heq : (-(fun s : ℝ => f (s,p)) ∘ Neg.neg) = (fun s => F (s,p)) := by funext s; rfl
    rw [← heq]
    simpa only [D',mul_neg,mul_one,neg_neg] using H
  obtain ⟨δ,hδ,hδNeg⟩ := horizon_generator_compact_inward_ray_sign F D' hF0 hD0 hD' R hR hDer
  refine ⟨min ρ (min ε δ),lt_min hρ (lt_min hε hδ),?_⟩
  intro p r hr
  have hρr : ‖r‖ < ρ := by
    rw [Real.norm_eq_abs]
    exact hr.trans_le (min_le_left ..)
  have hSides : Ψ (r,p) ∈ D ↔ f (r,p) < 0 :=
    show (r,p) ∈ G from interior_subset (hGρ r hρr p)
  rw [hSides]
  rcases lt_trichotomy r 0 with hm|rfl|hp
  · have hr' : -r < δ := by
      rw [abs_of_neg hm] at hr
      exact hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have H := hδNeg p (-r) (neg_pos.mpr hm) hr'
    simp only [F,neg_neg,neg_lt_zero] at H
    exact iff_of_false (not_lt_of_ge H.le) (not_lt_of_ge hm.le)
  · rw [h0]
  · have hr' : r < ε := by
      rw [abs_of_pos hp] at hr
      exact hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact iff_of_true (hεPos p r hp hr') hp

end
end EMClassification
#print axioms EMClassification.horizon_actual_compact_tube_two_sides_from_local_sign
