import TOD6_HORIZON_GENERATOR_ORIGINAL_COMPLETE_NORMALIZED_CLOCK_R2
import CAUSAL_POSITIVE_AFFINE_PIECE_R3

open Set Function
open scoped Manifold
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem horizon_actual_velocity_reparametrization
    (c : ℝ → M) (ψ : ℝ → ℝ) (t κ : ℝ)
    (hc : MDifferentiableAt RModel STModel c (ψ t))
    (hψ : HasDerivAt ψ κ t) :
    velocity (c ∘ ψ) t = κ • velocity c (ψ t) := by
  have ha : MDifferentiableAt RModel RModel ψ t :=
    mdifferentiableAt_iff_differentiableAt.mpr hψ.differentiableAt
  have hinner : mfderiv RModel RModel ψ t (show TangentSpace RModel t from (1 : ℝ)) =
      (show TangentSpace RModel (ψ t) from κ) := by
    rw [mfderiv_eq_fderiv, hψ.hasFDerivAt.fderiv]
    change (1:ℝ) • κ = κ
    exact one_smul ℝ κ
  have hcomp : mfderiv RModel STModel (c ∘ ψ) t =
      (mfderiv RModel STModel c (ψ t)).comp (mfderiv RModel RModel ψ t) :=
    mfderiv_comp t hc ha
  change mfderiv RModel STModel (c ∘ ψ) t (show TangentSpace RModel t from (1 : ℝ)) =
    κ • mfderiv RModel STModel c (ψ t) (show TangentSpace RModel (ψ t) from (1 : ℝ))
  rw [hcomp,ContinuousLinearMap.comp_apply,hinner]
  let L := mfderiv RModel STModel c (ψ t)
  let uno : TangentSpace RModel (ψ t) := (1 : ℝ)
  calc
    L κ = L (κ • uno) := congrArg L (mul_one κ).symm
    _ = κ • L uno := L.map_smul κ uno

/-- The observer-normalized actual generator is still defined for all
    real times with exactly the same compact invariant orbit image. -/
theorem horizon_original_normalization_preserves_actual_complete_orbit
    (γ : ℝ → M) (X : (q : M) → TVec q)
    (hγ : ∀ t, MDifferentiableAt RModel STModel γ t)
    (hX : ∀ t, velocity γ t = X (γ t))
    (a : M → ℝ) (ha : Continuous (a ∘ γ)) (A : ℝ) (hA : 0 < A)
    (hpos : ∀ t, 0 < a (γ t)) (hupper : ∀ t, a (γ t) ≤ A) :
    ∃ Γ : ℝ → M, Γ 0 = γ 0 ∧ range Γ = range γ ∧
      ∀ t, MDifferentiableAt RModel STModel Γ t ∧
        velocity Γ t = a (Γ t) • X (Γ t) := by
  obtain ⟨ψ,_,h0,hs,_,hD⟩ :=
    horizon_original_complete_normalized_generator_clock (a ∘ γ) ha A hA hpos hupper
  refine ⟨γ ∘ ψ,congrArg γ h0,hs.range_comp γ,?_⟩
  intro t
  have hd : MDifferentiableAt RModel RModel ψ t :=
    mdifferentiableAt_iff_differentiableAt.mpr (hD t).differentiableAt
  refine ⟨(hγ (ψ t)).comp t hd,?_⟩
  rw [horizon_actual_velocity_reparametrization γ ψ t _ (hγ (ψ t)) (hD t), hX]
  rfl

end EMClassification
#print axioms EMClassification.horizon_actual_velocity_reparametrization
#print axioms EMClassification.horizon_original_normalization_preserves_actual_complete_orbit