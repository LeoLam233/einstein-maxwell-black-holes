import TOD6_OTHER_END_ACTUAL_INTRINSIC_PRESSURE_READS_ACTIVE_MAX_ROOT_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Read the intrinsic pressure on the actual projected maximum-root section.
The inactive sign is computed from the signed room, rather than imposed.
This also produces the equality used at a tie by the Lipschitz gluing. -/
theorem other_end_actual_intrinsic_projected_root_pressure_any_witness_direction
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (A : Set M)
    (X : ℝ → SpaceModel) (e d : SpaceModel)
    (a b s t : ℝ) (f g : SpaceModel → ℝ)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hf : f (X s) = 0) (hg : g (X t) = 0)
    (hF : StrictMonoOn (f ∘ X) (Ioo a b))
    (hG : StrictMonoOn (g ∘ X) (Ioo a b))
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel) (P : ℝ) :
    let x := X (max s t)
    ContinuousAt j x →
    OtherEndWrittenInwardPressureAt j x e (𝓝[A] (j x)) I U P →
    (∀ᶠ y in 𝓝 x, j y ∈ A ↔ 0 < f y ∧ 0 < g y) →
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    0 < fderiv ℝ f x d → 0 < fderiv ℝ g x d →
    P = (if 0 ≤ s-t then otherEndWrittenInwardPairing I f U (X s)
      else otherEndWrittenInwardPairing I g U (X t)) ∧
    (s=t → otherEndWrittenInwardPairing I f U (X s) =
      otherEndWrittenInwardPairing I g U (X t)) := by
  intro x hj hP hSign hfD hgD heF heG
  obtain ⟨_,hLt,hGt,hEq⟩ := other_end_actual_max_root_has_exact_active_constraints
    a b s t (f ∘ X) (g ∘ X) hs ht hf hg hF hG
  have hRead := other_end_actual_intrinsic_pressure_reads_active_max_root
    j x e d (𝓝[A] (j x)) I U hj P hP A f g rfl hSign hfD hgD heF heG s t hLt hGt hEq
  constructor
  · by_cases h : 0 ≤ s-t
    · have h' : t ≤ s := sub_nonneg.mp h
      simpa only [ite_eq_left h, x, max_eq_left h'] using hRead
    · have h' : s ≤ t := le_of_lt (sub_neg.mp (lt_of_not_ge h))
      simpa only [ite_eq_right h, x, max_eq_right h'] using hRead
  · intro h
    obtain ⟨h₁,h₂⟩ := other_end_actual_intrinsic_pressure_pays_two_room_values_at_tie
      j x e d (𝓝[A] (j x)) I U hj P hP A f g rfl hSign
      (hEq h).1 (hEq h).2 hfD hgD heF heG
    have hx₁ : x = X s := by simp only [x,max_eq_left h.ge]
    have hx₂ : x = X t := by simp only [x,max_eq_right h.le]
    rw [← hx₁, ← hx₂]
    exact h₁.trans h₂.symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_intrinsic_projected_root_pressure_any_witness_direction
