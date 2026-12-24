import C30RTod5TheActualTwoDimensionalPositiveScreenPaysItsSmoothOriginalWeakEnergyFactorAndLiteralWeightedDriftPairing
import Mathlib.MeasureTheory.Function.L2Space

namespace EMClassification.Tod4
open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false

/-- The two paid Hilbert columns in a genuine physical angle room
are paired in its own real area density. The same identity with zero
drift and identical arguments gives the local squared gradient norm. -/
theorem c30rTod5_the_actual_two_L2_column_pairings_are_exactly_the_original_measured_screen_bilinear_integral
    {X:Type*}[MeasurableSpace X](ν:Measure X)
    (a b c density χ:X→ℝ)(du drift dv:X→ℝ×ℝ)
    (piv:∀ᵐ x ∂ν,0<a x ∧ 0≤c x-(b x)^2/a x)
    (w:∀ᵐ x ∂ν,0≤χ x*density x) :
    let F:=fun x v=>Real.sqrt (χ x*density x) • c30rTod5ActualScreenEnergyPair (a x) (b x) (c x) v
    ∀ (G₁ G₂ K₁ K₂ T₁ T₂:Lp ℝ 2 ν),
    (G₁:X→ℝ)=ᵐ[ν](fun x=>(F x (du x)).1)→
    (G₂:X→ℝ)=ᵐ[ν](fun x=>(F x (du x)).2)→
    (K₁:X→ℝ)=ᵐ[ν](fun x=>(F x (drift x)).1)→
    (K₂:X→ℝ)=ᵐ[ν](fun x=>(F x (drift x)).2)→
    (T₁:X→ℝ)=ᵐ[ν](fun x=>(F x (dv x)).1)→
    (T₂:X→ℝ)=ᵐ[ν](fun x=>(F x (dv x)).2)→
    let E:=fun x=>χ x*density x*(c30rTod5ActualScreenDualPair (a x) (b x) (c x) (du x) (dv x)+
            c30rTod5ActualScreenDualPair (a x) (b x) (c x) (drift x) (dv x))
    Integrable E ν ∧ inner ℝ (G₁+K₁) T₁+inner ℝ (G₂+K₂) T₂=∫ x,E x ∂ν := by
  intro F G₁ G₂ K₁ K₂ T₁ T₂ g₁ g₂ k₁ k₂ t₁ t₂ E
  let e₁:=fun x:X=>inner ℝ ((G₁+K₁) x) (T₁ x)
  let e₂:=fun x:X=>inner ℝ ((G₂+K₂) x) (T₂ x)
  have i₁:Integrable e₁ ν:=L2.integrable_inner (𝕜:=ℝ) _ _
  have i₂:Integrable e₂ ν:=L2.integrable_inner (𝕜:=ℝ) _ _
  have eq:(fun x=>e₁ x+e₂ x)=ᵐ[ν] E:=by
    have w₀:=(c30rTod5_same_partition_weight_on_trial_and_test_columns_gives_exact_physical_weak_energy ν
      a b c density χ du drift dv piv w).1
    filter_upwards [w₀,Lp.coeFn_add G₁ K₁,Lp.coeFn_add G₂ K₂,g₁,g₂,k₁,k₂,t₁,t₂] with x E₀ p₁ p₂ a₁ a₂ b₁ b₂ c₁ c₂
    change (G₁+K₁) x=G₁ x+K₁ x at p₁
    change (G₂+K₂) x=G₂ x+K₂ x at p₂
    change (inner ℝ ((G₁+K₁) x) (T₁ x)+inner ℝ ((G₂+K₂) x) (T₂ x))=E x
    rw [p₁,p₂,a₁,a₂,b₁,b₂,c₁,c₂]
    have realPair(p q:ℝ):inner ℝ p q=p*q:=by simp [RCLike.inner_apply,mul_comm]
    rw [realPair,realPair]
    exact E₀
  have si:Integrable (fun x=>e₁ x+e₂ x) ν:=i₁.add i₂
  refine ⟨si.congr eq,?_⟩
  change inner ℝ (G₁+K₁) T₁+inner ℝ (G₂+K₂) T₂=_
  rw [L2.inner_def,L2.inner_def]
  change (∫ x,e₁ x ∂ν)+(∫ x,e₂ x ∂ν)=_
  exact (integral_add i₁ i₂).symm.trans (integral_congr_ae eq)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_two_L2_column_pairings_are_exactly_the_original_measured_screen_bilinear_integral