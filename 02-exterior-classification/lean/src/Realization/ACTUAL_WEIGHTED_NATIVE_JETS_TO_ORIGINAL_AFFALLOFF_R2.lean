
import TOD2_REALIZATION_ACTUAL_COMPACT_PROFILE_TIMES_TRUE_RADIUS_POWER_ALL_JETS_R4

/-! Convert the real integer reciprocal-radius estimates into the
literal source AF scale, on the same open coordinate labels. -/
namespace EMClassification.ConverseGlue
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1460000

theorem original_actual_derivative_falloff_from_same_integer_weighted_jets
    (f:SpaceModel→ℝ) (R:ℝ) (R₁:1≤R) (m a k:ℕ) (MA:a≤m)
    (H:∀n:ℕ,∃C>0,∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ n f x‖≤C/‖x‖^(n+m)) :
    DerivativeFalloff R (a:ℝ) k f := by
  choose c c0 A using (fun i:Fin (k+1)=>H i.val)
  let C:=1+∑i:Fin (k+1),c i
  have C0:0<C:=add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _=>(c0 i).le))
  refine ⟨C,C0,fun x X n N=>?_⟩
  let i:Fin (k+1):=⟨n,by omega⟩
  have CC : c i≤C:=
    (Finset.single_le_sum (f:=c) (fun j _=>(c0 j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have X₁:1<‖x‖:=R₁.trans_lt X
  have X₀:0<‖x‖:=zero_lt_one.trans X₁
  have P : ‖x‖^(n+a)≤‖x‖^(n+m):=pow_le_pow_right₀ X₁.le (Nat.add_le_add_left MA _)
  have J : ‖x‖ ^ (-(a:ℝ)-(n:ℝ))=(‖x‖^(n+a))⁻¹:=by
    rw [show -(a:ℝ)-(n:ℝ)=-((n+a:ℕ):ℝ) from by push_cast; ring,
      Real.rpow_neg X₀.le,Real.rpow_natCast]
  calc
    _≤c i/‖x‖^(n+m):=A i x X
    _≤c i/‖x‖^(n+a):=div_le_div_of_nonneg_left (c0 i).le (pow_pos X₀ _) P
    _≤_:=by rw [J,←div_eq_mul_inv]; exact div_le_div_of_nonneg_right CC (pow_nonneg X₀.le _)

theorem original_actual_derivative_falloff_transfers_on_exact_same_open_tail
    (f g:SpaceModel→ℝ) (R a:ℝ) (k:ℕ) (H:EqOn f g {x:SpaceModel|R<‖x‖})
    (G:DerivativeFalloff R a k g) : DerivativeFalloff R a k f := by
  obtain ⟨C,C₀,G⟩:=G
  refine ⟨C,C₀,fun x X j J=>?_⟩
  have E : f=ᶠ[𝓝 x]g:=Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds X) H
  have R₀ : f=ᶠ[𝓝[(univ:Set SpaceModel)] x]g:=by simpa only [nhdsWithin_univ] using E
  have P : iteratedFDeriv ℝ j f x=iteratedFDeriv ℝ j g x:=by
    simpa only [iteratedFDerivWithin_univ] using R₀.iteratedFDerivWithin_eq (𝕜:=ℝ) E.eq_of_nhds j
  rw [P]
  exact G x X j J

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_derivative_falloff_from_same_integer_weighted_jets
#print axioms EMClassification.ConverseGlue.original_actual_derivative_falloff_transfers_on_exact_same_open_tail
