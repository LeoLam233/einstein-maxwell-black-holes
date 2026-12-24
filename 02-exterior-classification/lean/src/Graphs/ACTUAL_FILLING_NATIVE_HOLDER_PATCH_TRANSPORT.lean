import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! A reconciled physical cutoff term carries its original
Hölder price into another actual chart. Near a nonzero term
the true overlap map pays a local Lipschitz factor; separated
pairs pay only the original bounded amplitudes. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology
noncomputable section

theorem actualFilling_Holder_cutoff_term_same_overlap_price
    (U : Set SpaceModel) (α ε K M F : ℝ)
    (α₀ : 0≤α) (ε₀ : 0<ε) (K₀ : 0≤K) (M₀ : 0≤M) (F₀ : 0≤F)
    (η : SpaceModel→ℝ) (a : SpaceModel→SpaceModel) (f : SpaceModel→ℝ)
    (ηH : ActualGraphLocalScalarHolderBound U α K η)
    (Fh : actualNewtonScalarHolderBound α F f)
    (side : ∀ x∈U,∀ y∈U,η x≠0→‖x-y‖<ε→‖a x-a y‖≤M*‖x-y‖) :
    ActualGraphLocalScalarHolderBound U α
      (K*F+K*F*M^α+2*K*F/ε^α) (fun x=>η x*f (a x)) := by
  have KF : 0≤K*F := mul_nonneg K₀ F₀
  have eP : 0<ε^α := Real.rpow_pos_of_pos ε₀ α
  have b₁ : 0≤K*F*M^α := mul_nonneg KF (Real.rpow_nonneg M₀ α)
  have b₂ : 0≤2*K*F/ε^α := by positivity
  let C := K*F+K*F*M^α+2*K*F/ε^α
  have sup (x : SpaceModel) (hx : x∈U) : |η x*f (a x)|≤K*F := by
    rw [abs_mul]
    exact mul_le_mul (ηH.1 x hx) (Fh.1 (a x)) (abs_nonneg _) K₀
  refine ⟨fun x hx=>(sup x hx).trans (by change _≤C;dsimp [C];linarith only [b₁,b₂]),?_⟩
  have near (x y : SpaceModel) (hx : x∈U) (hy : y∈U) (x₀ : η x≠0) (ep : ‖x-y‖<ε) :
      |η x*f (a x)-η y*f (a y)|≤C*‖x-y‖^α := by
    have dp : 0≤‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) α
    have h := Real.rpow_le_rpow (norm_nonneg _) (side x hx y hy x₀ ep) α₀
    rw [Real.mul_rpow M₀ (norm_nonneg _)] at h
    have d := (Fh.2 (a x) (a y)).trans (mul_le_mul_of_nonneg_left h F₀)
    have B := mul_le_mul (ηH.1 x hx) d (abs_nonneg _) K₀
    have D := mul_le_mul (ηH.2 x hx y hy) (Fh.1 (a y)) (abs_nonneg _) (mul_nonneg K₀ dp)
    rw [show η x*f (a x)-η y*f (a y)=
      η x*(f (a x)-f (a y))+(η x-η y)*f (a y) by ring]
    calc
      _ ≤ |η x*(f (a x)-f (a y))|+|(η x-η y)*f (a y)| := abs_add_le _ _
      _ ≤ K*(F*(M^α*‖x-y‖^α))+(K*‖x-y‖^α)*F := by rw [abs_mul,abs_mul]; exact add_le_add B D
      _ = (K*F+K*F*M^α)*‖x-y‖^α := by ring
      _ ≤ C*‖x-y‖^α := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b₂) dp
  intro x hx y hy
  by_cases ep : ‖x-y‖<ε
  · by_cases x₀ : η x=0
    · by_cases y₀ : η y=0
      · simp only [x₀,y₀,zero_mul,sub_zero,abs_zero]
        have Cp : 0≤C := by dsimp [C];linarith only [KF,b₁,b₂]
        exact mul_nonneg Cp (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [abs_sub_comm,norm_sub_rev x y]
        exact near y x hy hx y₀ (by rwa [norm_sub_rev])
    · exact near x y hx hy x₀ ep
  · have H := Real.rpow_le_rpow ε₀.le (not_lt.mp ep) α₀
    have D := mul_le_mul_of_nonneg_left H b₂
    have E := (div_mul_cancel₀ (2*K*F) eP.ne')
    have Cp : 2*K*F/ε^α≤C := by dsimp [C];linarith only [KF,b₁]
    calc
      _ ≤ |η x*f (a x)|+|η y*f (a y)| := abs_sub _ _
      _ ≤ K*F+K*F := add_le_add (sup x hx) (sup y hy)
      _ = (2*K*F/ε^α)*ε^α := by rw [E];ring
      _ ≤ (2*K*F/ε^α)*‖x-y‖^α := D
      _ ≤ _ := mul_le_mul_of_nonneg_right Cp (Real.rpow_nonneg (norm_nonneg _) _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_Holder_cutoff_term_same_overlap_price