import C30RTod5OneActualPowerClockUsesTheSameCoefficientForItsUniformInverseAndSpatialConePrices
import C30RTod5TheSamePositiveGravityGaussianClockHasItsUniformNativeSpacelikeRadialAndAngularReserve

namespace EMClassification.Tod4
open Set Function Matrix WedgeEdge
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- All numerically possible reads of the same six native Gaussian slots
under a common coefficient bound and screen lower bound. -/
private structure OriginalUniformSlotBudget (A m : ℝ) where
  f : ℝ
  h₂ : ℝ
  h₃ : ℝ
  p : ℝ
  q : ℝ
  s : ℝ
  ff : |f|≤A
  hh : |h₂|≤A
  kk : |h₃|≤A
  lower : ∀ y:ℝ×ℝ,m*‖y‖^2≤p*y.1^2+2*q*y.1*y.2+s*y.2^2

private def linearAngularRead {A m:ℝ} (x:OriginalUniformSlotBudget A m) :
    (ℝ×ℝ)→L[ℝ]ℝ :=
  x.h₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + x.h₃ • ContinuousLinearMap.snd ℝ ℝ ℝ

private def bilinearAngularRead {A m:ℝ} (x:OriginalUniformSlotBudget A m) :
    (ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ)
     (x.p • ContinuousLinearMap.fst ℝ ℝ ℝ + x.q • ContinuousLinearMap.snd ℝ ℝ ℝ) +
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ)
     (x.q • ContinuousLinearMap.fst ℝ ℝ ℝ + x.s • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem linearAngularRead_eval {A m:ℝ} (x:OriginalUniformSlotBudget A m) (y:ℝ×ℝ) :
    linearAngularRead x y=x.h₂*y.1+x.h₃*y.2 := rfl

private theorem bilinearAngularRead_diag {A m:ℝ} (x:OriginalUniformSlotBudget A m) (y:ℝ×ℝ) :
    bilinearAngularRead x y y=x.p*y.1^2+2*x.q*y.1*y.2+x.s*y.2^2 := by
  change y.1*(x.p*y.1+x.q*y.2)+y.2*(x.q*y.1+x.s*y.2)=_
  ring

private theorem linearAngularRead_price {A m:ℝ} (A₀:0≤A) (x:OriginalUniformSlotBudget A m) :
    ‖linearAngularRead x‖≤2*A := by
  apply (linearAngularRead x).opNorm_le_bound (by positivity)
  intro v
  rw [linearAngularRead_eval,Real.norm_eq_abs]
  have q:|v.1|≤‖v‖:=by rw [Prod.norm_def,Real.norm_eq_abs];exact le_max_left _ _
  have r:|v.2|≤‖v‖:=by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs];exact le_max_right _ _
  calc
    _≤ |x.h₂*v.1|+|x.h₃*v.2| := abs_add_le _ _
    _≤ A*‖v‖+A*‖v‖ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul x.hh q (abs_nonneg _) A₀)
        (mul_le_mul x.kk r (abs_nonneg _) A₀)
    _=_ := by ring

/-- A single scalar power correction and one positive spatial gap work
at every genuine read with these fixed angular prices; the ordinary
positive-gravity version has its own common small rescaled radius.
These witnesses are independent of which original angular room is
being read, and do not require a choice of a global angular frame. -/
theorem c30rTod5_the_same_uniform_actual_angular_slot_prices_pay_one_power_clock_coefficient_and_one_positive_gravity_spatial_radius
    (m A:ℝ) (mp:0<m) (A₀:0≤A) :
    (∃ a>0,a≤1 ∧ a*max A 0≤1 ∧ ∃ d>0,
      ∀ f h₂ h₃ p q s:ℝ,|f|≤A→|h₂|≤A→|h₃|≤A→
        (∀ y:ℝ×ℝ,m*‖y‖^2≤p*y.1^2+2*q*y.1*y.2+s*y.2^2)→
      ∀ (b:ℝ) (y:ℝ×ℝ),d*‖(b,y)‖^2≤(2*a+a^2*f)*b^2+
        2*a*b*(h₂*y.1+h₃*y.2)+(p*y.1^2+2*q*y.1*y.2+s*y.2^2)) ∧
    (∃ ε>0,∃ d>0,∀ f h₂ h₃ p q s:ℝ,|f|≤A→|h₂|≤A→|h₃|≤A→
        (∀ y:ℝ×ℝ,m*‖y‖^2≤p*y.1^2+2*q*y.1*y.2+s*y.2^2)→
      ∀ (ρ b:ℝ) (y:ℝ×ℝ),0<ρ→ρ≤ε→d*‖(b,y)‖^2≤
        (1+ρ^2*f/4)*b^2+ρ*b*(h₂*y.1+h₃*y.2)+(p*y.1^2+2*q*y.1*y.2+s*y.2^2)) := by
  let X:=OriginalUniformSlotBudget A m
  have h₀:0≤2*A := by positivity
  have pos : ∀ x:X,∀ y:ℝ×ℝ,m*‖y‖^2≤bilinearAngularRead x y y := by
    intro x y
    rw [bilinearAngularRead_diag]
    exact x.lower y
  obtain ⟨a,ap,aw,aA,d,dp,g⟩ :=
    c30rTod5_one_coefficient_of_the_same_physical_gaussian_power_clock_pays_its_spatial_gap_and_reserves_any_uniform_radial_inverse_bound
      (OriginalUniformSlotBudget.f : X→ℝ) linearAngularRead bilinearAngularRead
      m A (2*A) A mp A₀ h₀ (fun x=>x.ff) (linearAngularRead_price A₀) pos
  obtain ⟨ε,ep,d',dp',g'⟩ :=
    c30rTod5_the_native_positive_gravity_clock_spatial_block_has_one_uniform_positive_lower_bound_from_its_original_bounded_gaussian_rows
      (OriginalUniformSlotBudget.f : X→ℝ) linearAngularRead bilinearAngularRead
      m A (2*A) mp A₀ h₀ (fun x=>x.ff) (linearAngularRead_price A₀) pos
  refine ⟨⟨a,ap,aw,aA,d,dp,?_⟩,⟨ε,ep,d',dp',?_⟩⟩
  · intro f h₂ h₃ p q s F H K sp b y
    let x : X := ⟨f,h₂,h₃,p,q,s,F,H,K,sp⟩
    have r:=g x b y
    rw [linearAngularRead_eval,bilinearAngularRead_diag] at r
    exact r
  · intro f h₂ h₃ p q s F H K sp ρ b y R S
    let x : X := ⟨f,h₂,h₃,p,q,s,F,H,K,sp⟩
    have r:=g' x ρ b y R S
    rw [linearAngularRead_eval,bilinearAngularRead_diag] at r
    exact r

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_uniform_actual_angular_slot_prices_pay_one_power_clock_coefficient_and_one_positive_gravity_spatial_radius
