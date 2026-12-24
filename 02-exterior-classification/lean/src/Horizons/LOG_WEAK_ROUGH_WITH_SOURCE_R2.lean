import TOD6_HORIZON_MOSER_LOG_WEAK_TRANSFER
import TOD6_HORIZON_LOG_CHAIN_RULE_R4
import TOD6_HORIZON_ROUGH_TEST_LIPSCHITZ_PRODUCT_R3
import Mathlib.Analysis.Calculus.Rademacher

open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The exact rough quotient test transfers the physical divergence
supersolution to the logarithmic weak inequality, with the bounded
drift retained inside the original divergence. -/
theorem horizon_log_weak_of_rough_divergence_with_source
    {ι : Type*} [Fintype ι] (e : ι → SpaceModel)
    (A b c : SpaceModel → ι → ℝ) (d : SpaceModel → ℝ) (Q : Set SpaceModel)
    (v ψ : SpaceModel → ℝ) {Cv Cψ Mψ : NNReal}
    (hv : LipschitzWith Cv v) (hψ : LipschitzWith Cψ ψ)
    (hvPos : ∀ x, 0 ≤ v x) (hψPos : ∀ x, 0 ≤ ψ x)
    (hψB : ∀ x, |ψ x| ≤ Mψ) (hψS : tsupport ψ ⊆ Q)
    (τ : NNReal) (hτ : 0 < τ)
    (hWeak : ∀ (f : SpaceModel → ℝ) (C : NNReal), LipschitzWith C f →
      (∀ x, 0 ≤ f x) → tsupport f ⊆ Q →
      0 ≤ ∫ x : SpaceModel, (∑ i, (A x i+b x i*v x)*fderiv ℝ f x (e i))+
        ((∑ i, c x i*fderiv ℝ v x (e i))+d x*v x)*f x) :
    let P := fun x i => -(A x i+b x i*v x)/(v x+τ)
    let Dz := fun x i => -(fderiv ℝ v x (e i))/(v x+τ)
    0 ≤ ∫ x : SpaceModel, -(∑ i, P x i*fderiv ℝ ψ x (e i)) -
      ψ x*((∑ i, (P x i+c x i)*Dz x i)-d x*v x/(v x+τ)) := by
  dsimp only
  have ht : (0:ℝ) < τ := hτ
  let g := fun x => (v x+(τ:ℝ))⁻¹
  let φ := fun x => ψ x*g x
  have hg := horizon_lipschitz_reciprocal_shift v τ hτ hv hvPos
  have hgB (x : SpaceModel) : |g x| ≤ ((τ⁻¹ : NNReal):ℝ) := by
    change |(v x+(τ:ℝ))⁻¹| ≤ _
    rw [abs_of_nonneg (inv_nonneg.mpr (add_nonneg (hvPos x) ht.le)),NNReal.coe_inv]
    exact (inv_le_inv₀ (by linarith [hvPos x]) ht).2 (le_add_of_nonneg_left (hvPos x))
  have hLip := horizon_bounded_lipschitz_mul ψ g hψ hg hψB hgB
  have hPos (x : SpaceModel) : 0 ≤ φ x :=
    mul_nonneg (hψPos x) (inv_nonneg.mpr (add_nonneg (hvPos x) ht.le))
  have hS : tsupport φ ⊆ Q := by
    apply subset_trans _ hψS
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply subset_tsupport ψ
    intro h
    exact hx (by simp [φ,h])
  have hWh := hWeak φ _ hLip hPos hS
  have hEq : ∀ᵐ x ∂(volume : Measure SpaceModel), ∀ i,
      fderiv ℝ φ x (e i) = fderiv ℝ ψ x (e i)/(v x+τ) -
        ψ x*fderiv ℝ v x (e i)/(v x+τ)^2 := by
    filter_upwards [hv.ae_differentiableAt (μ:=(volume : Measure SpaceModel)),
      hψ.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with x hvx hψx i
    have hDen : v x+(τ:ℝ) ≠ 0 := (add_pos_of_nonneg_of_pos (hvPos x) ht).ne'
    simpa only [φ,g,div_eq_mul_inv] using horizon_log_test_quotient_derivative hvx hψx hDen (e i)
  have hτa : ∀ᵐ x ∂(volume : Measure SpaceModel), v x+(τ:ℝ) ≠ 0 :=
    Eventually.of_forall (fun x => (add_pos_of_nonneg_of_pos (hvPos x) ht).ne')
  have hWEq : (fun x => ∑ i, (A x i+b x i*v x)*fderiv ℝ φ x (e i)) =ᵐ[(volume : Measure SpaceModel)]
      (fun x => ∑ i, (A x i+b x i*v x)*
        (fderiv ℝ ψ x (e i)/(v x+τ) - ψ x*fderiv ℝ v x (e i)/(v x+τ)^2)) := by
    filter_upwards [hEq] with x hx
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i]
  have hOrig : (fun x => (∑ i, (A x i+b x i*v x)*fderiv ℝ φ x (e i))+
      ((∑ i, c x i*fderiv ℝ v x (e i))+d x*v x)*φ x) =ᵐ[(volume : Measure SpaceModel)]
    (fun x => (∑ i, (A x i+b x i*v x)*
        (fderiv ℝ ψ x (e i)/(v x+τ) - ψ x*fderiv ℝ v x (e i)/(v x+τ)^2))+
      ((∑ i, c x i*fderiv ℝ v x (e i))+d x*v x)*(ψ x/(v x+τ))) := by
    filter_upwards [hWEq] with x hx
    rw [hx]
    rfl
  rw [integral_congr_ae hOrig] at hWh
  exact horizon_moser_log_weak_transfer (volume : Measure SpaceModel) A b c
    (fun x i => fderiv ℝ v x (e i)) (fun x i => fderiv ℝ ψ x (e i)) v ψ d τ hτa hWh

end
end EMClassification
#print axioms EMClassification.horizon_log_weak_of_rough_divergence_with_source