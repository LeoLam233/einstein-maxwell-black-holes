import TOD6_HORIZON_FRAME_TUPLE_SUBSEQ_R2
import TOD6_HORIZON_SPATIAL_FRAME_BOUND_R2
import TOD6_HORIZON_FRAME_EVENTUAL_BOUND_R2

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The compact rotation factor in the stationary-returns argument.
Eight prescribed physical spacelike axes (source and target) have
one simultaneous subsequence. Each axis carries its own slot's
true unit and time-orthogonality relation. -/
theorem horizon_compact_spatial_axes
    (hDim : Module.finrank ℝ E = 4)
    (B : ℕ → Fin 8 → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (q : ℕ → Fin 8 → Fin 4 → E) (q₀ : Fin 8 → Fin 4 → E)
    (a : ℕ → Fin 8 → E)
    (hQ : ∀ i j, Tendsto (fun n => q n i j) atTop (𝓝 (q₀ i j)))
    (hPhys : ∀ᶠ n in atTop, ∀ i,
      (∀ k l, B n i (q n i k) (q n i l) = if k=l then horizonLorentzFrameSign k else 0) ∧
      B n i (q n i 0) (a n i) = 0 ∧ B n i (a n i) (a n i) = 1) :
    ∃ v : Fin 8 → E, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i, Tendsto (fun n => a (σ n) i) atTop (𝓝 (v i)) := by
  classical
  have hN (i : Fin 8) := horizon_eventually_bounded_convergent_frame
    (fun n => q n i) (q₀ i) (hQ i)
  choose Q hQpos hQB using hN
  let C := ∑ i, Q i
  have hCQ (i : Fin 8) : Q i ≤ C := by
    exact Finset.single_le_sum (fun j _ => (hQpos j).le) (Finset.mem_univ i)
  have hBW : ∀ᶠ n in atTop, ∀ i j, ‖q n i j‖ ≤ C := by
    have hAll : ∀ᶠ n in atTop, ∀ i j, ‖q n i j‖ ≤ Q i := Filter.eventually_all.mpr hQB
    exact hAll.mono fun n h i j => (h i j).trans (hCQ i)
  have hA : ∀ᶠ n in atTop, ∀ i, ‖a n i‖ ≤ 3*C := by
    filter_upwards [hPhys,hBW] with n hP hW i
    exact horizon_spatial_unit_frame_bound hDim (B n i) (q n i)
      (hP i).1 (hW i) (a n i) (hP i).2.1 (hP i).2.2
  exact horizon_frame_tuple_subsequence a hA

end
end EMClassification
#print axioms EMClassification.horizon_compact_spatial_axes

