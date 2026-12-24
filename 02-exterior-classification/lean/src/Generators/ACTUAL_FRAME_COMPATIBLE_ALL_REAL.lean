import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_SEGMENT_JOIN_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {ι E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compatible finite original frame trajectories glue to one
all-real frame. The chosen finite horizon need not vary continuously;
on a neighborhood of each time the result is the same finite
trajectory by original chart uniqueness. -/
theorem original_frame_from_all_compatible_finite_trajectories
    (U : ι → Set ℝ) (W : ι → ℝ → E → F) (A : ι → ℝ → F → F)
    (u : E)
    (hFinite : ∀ n : ℕ, ∃ c : ℝ → E, c 0 = u ∧
      ∀ t ∈ Icc (-(n:ℝ)) n, HorizonFrameAt U W A c t)
    (hUnique : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∀ f g : ℝ → E,
      f 0 = g 0 →
      (∀ t ∈ Icc a b, HorizonFrameAt U W A f t) →
      (∀ t ∈ Icc a b, HorizonFrameAt U W A g t) →
        EqOn f g (Icc a b)) :
    ∃ c : ℝ → E, c 0 = u ∧ ∀ t : ℝ, HorizonFrameAt U W A c t := by
  classical
  choose C hC0 hC using hFinite
  choose N hN using fun r : ℝ => exists_nat_gt |r|
  let c := fun r : ℝ => C (N r) r
  refine ⟨c,hC0 (N 0),?_⟩
  intro t
  let n := N t
  have ht : t ∈ Ioo (-(n:ℝ)) n := abs_lt.mp (hN t)
  have he : c =ᶠ[𝓝 t] C n := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs
    let m := N s
    let a := max (-(n:ℝ)) (-(m:ℝ))
    let b := min (n:ℝ) m
    have ha : a ≤ 0 := max_le (neg_nonpos.mpr (Nat.cast_nonneg _))
      (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hb : 0 ≤ b := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h₁ : Icc a b ⊆ Icc (-(n:ℝ)) n :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have h₂ : Icc a b ⊆ Icc (-(m:ℝ)) m :=
      Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    have hsm : s ∈ Ioo (-(m:ℝ)) m := abs_lt.mp (hN s)
    have hmem : s ∈ Icc a b := ⟨max_le hs.1.le hsm.1.le,le_min hs.2.le hsm.2.le⟩
    exact hUnique a b ha hb (C m) (C n) ((hC0 m).trans (hC0 n).symm)
      (fun r hr => hC m r (h₂ hr)) (fun r hr => hC n r (h₁ hr)) hmem
  exact horizon_frameAt_congr U W A (hC n t ⟨ht.1.le,ht.2.le⟩) he

end
end EMClassification
#print axioms EMClassification.original_frame_from_all_compatible_finite_trajectories
