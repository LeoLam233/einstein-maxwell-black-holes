import TOD2_REALIZATION_ACTUAL_CAUSAL_WORD_TRUE_SMOOTH_MAP_TRANSPORT_R2
import TOD2_REALIZATION_ACTUAL_MANIFOLD_CLOCK_OBSERVABLE_GEOMETRY_R4
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Strict positivity of the differential against the physical
future cone makes a true scalar level acausal, for the actual
finite confined causal words. Ambient acausality follows once
the same exterior is proved causally confined between endpoints. -/
namespace EMClassification.ConverseGlue
open Set Function
open scoped Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X]

theorem actual_temporal_scalar_increases_on_same_confined_causal_piece
    (g:MetricField X) (v:(x:X)→TVec x) (D:Set X) (τ:X→ℝ)
    (cτ:ContinuousOn τ D) (dτ:∀x∈D,MDifferentiableAt STModel RModel τ x)
    (T:∀x∈D,∀u:TVec x,FutureCausal g v x u→0<(show ℝ from mfderiv STModel RModel τ x u))
    (p q:D) (P:CausalPieceIn g v D p q) : τ p.val<τ q.val := by
  obtain ⟨γ,γ0,γ1,M,C,h⟩:=P
  have S : ContinuousOn (τ∘γ) (Icc (0:ℝ) 1):=cτ.comp C M
  have L : StrictMonoOn (τ∘γ) (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1) S
    rw [interior_Icc]
    intro t ht
    obtain ⟨d,F⟩:=h t ht
    have x:γ t∈D:=M (Ioo_subset_Icc_self ht)
    have J := dτ (γ t) x
    have H := (mdifferentiableAt_iff_differentiableAt.mp (J.comp t d)).hasFDerivAt.hasDerivAt
    rw [←mfderiv_eq_fderiv,mfderiv_comp t J d] at H
    rw [H.deriv]
    exact T (γ t) x (velocity γ t) F
  have l:=L (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) zero_lt_one
  simpa only [Function.comp_apply,γ0,γ1] using l

theorem actual_temporal_scalar_level_is_acausal_on_real_confined_exterior
    (g:MetricField X) (v:(x:X)→TVec x) (D:Set X) (τ:X→ℝ)
    (cτ:ContinuousOn τ D) (dτ:∀x∈D,MDifferentiableAt STModel RModel τ x)
    (T:∀x∈D,∀u:TVec x,FutureCausal g v x u→0<(show ℝ from mfderiv STModel RModel τ x u))
    (S:Set X) (SD:S⊆D) (level:ℝ) (τS:∀x∈S,τ x=level)
    (R:∀p q:D,CausalReach g v p.val q.val→CausalIn g v D p q) :
    Acausal g v S := by
  have less (p q:D) (H:CausalIn g v D p q):p=q∨τ p.val<τ q.val := by
    induction H with
    | refl => exact Or.inl rfl
    | @tail a b _ piece ind =>
      have J := actual_temporal_scalar_increases_on_same_confined_causal_piece g v D τ cτ dτ T a b piece
      rcases ind with E|K
      · exact Or.inr (E ▸ J)
      · exact Or.inr (K.trans J)
  intro p P q Q C
  rcases less ⟨p,SD P⟩ ⟨q,SD Q⟩ (R _ _ C) with E|N
  · exact congrArg Subtype.val E
  · change τ p<τ q at N
    rw [τS p P,τS q Q] at N
    exact (lt_irrefl level N).elim

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_temporal_scalar_increases_on_same_confined_causal_piece
#print axioms EMClassification.ConverseGlue.actual_temporal_scalar_level_is_acausal_on_real_confined_exterior
