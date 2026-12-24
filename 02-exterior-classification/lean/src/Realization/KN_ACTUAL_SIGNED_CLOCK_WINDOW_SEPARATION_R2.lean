import TOD2_REALIZATION_KN_OPPOSITE_SIGN_ACTUAL_TIME_PRIMITIVE_R2

/-! The true signed KN time charts have disjoint bounded
time windows sufficiently near the same root. Both horizon
orders are treated in the original physical r coordinate. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_clock_correction_runs_to_negative_infinity
    (P:Parameters) (target:ℝ) :
    ∃ δ > 0, ∀ r : ℝ, outer P < r → r < outer P + δ → originalKNExteriorClockCorrection P r < target := by
  let a := outer P
  let b := innerRoot P
  have gap : b≤a := kn_actual_outer_ge_inner P
  have a0 : 0<a := P.mass_pos.trans_le (kn_original_root_exact_and_nonnegative P a).2.2
  have A0 : 0<radialA P a := by unfold radialA;positivity
  by_cases h:a=b
  · let N := 1+|target|+a+1
    have N0 : 0<N := by unfold N;positivity
    let δ := min 1 (radialA P a/N)
    refine ⟨δ,lt_min_iff.mpr ⟨zero_lt_one,div_pos A0 N0⟩,?_⟩
    intro r ar rt
    have d0 : 0<r-a := sub_pos.mpr ar
    have dδ : r-a<δ := by
      change r<a+δ at rt
      linarith only [rt]
    have d1 : r-a<1 := dδ.trans_le (min_le_left _ _)
    have dN : r-a<radialA P a/N := dδ.trans_le (min_le_right _ _)
    have Nlarge : N<radialA P a/(r-a) := (lt_div_iff₀ d0).mpr
      (by simpa only [mul_comm] using (lt_div_iff₀ N0).mp dN)
    have l : Real.log (r-a)≤0 := Real.log_nonpos d0.le d1.le
    have lt : 2*a*Real.log (r-a)≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) l
    unfold originalKNExteriorClockCorrection
    rw [ite_eq_left h]
    change r+2*a*Real.log (r-a)-radialA P a/(r-a)<target
    unfold N at Nlarge
    linarith only [Nlarge,lt,d1,neg_abs_le target]
  · have gap0 : 0<a-b := sub_pos.mpr (lt_of_le_of_ne gap (Ne.symm h))
    let C := radialA P a/(a-b)
    let D := radialA P b/(a-b)
    have C0 : 0<C := div_pos A0 gap0
    have D0 : 0≤D := div_nonneg (by unfold radialA;positivity) gap0.le
    let B := a+1-D*Real.log (a-b)
    let z := (target-B-1)/C
    let δ := min 1 (Real.exp z)
    refine ⟨δ,lt_min_iff.mpr ⟨zero_lt_one,Real.exp_pos _⟩,?_⟩
    intro r ra rt
    have rt' : r<a+δ := rt
    have d0 : 0<r-a := sub_pos.mpr ra
    have dδ : r-a<δ := by linarith only [rt']
    have d1 : r-a<1 := dδ.trans_le (min_le_left _ _)
    have dx : r-a<Real.exp z := dδ.trans_le (min_le_right _ _)
    have log1 : Real.log (r-a)<z := (Real.log_lt_iff_lt_exp d0).2 dx
    have L : C*Real.log (r-a)<target-B-1 := by
      have l := mul_lt_mul_of_pos_left log1 C0
      exact l.trans_eq (by unfold z;field_simp [C0.ne'])
    have L2 : D*Real.log (a-b)≤D*Real.log (r-b) := mul_le_mul_of_nonneg_left
      (Real.log_le_log gap0 (by linarith only [ra])) D0
    unfold originalKNExteriorClockCorrection
    rw [ite_eq_right h]
    change r+C*Real.log (r-a)-D*Real.log (r-b)<target
    unfold B at L
    linarith only [L,L2,d1]

theorem kn_original_opposite_radial_clocks_separate_bounded_windows
    (P:Parameters) (A B:ℝ) :
    ∃ δ > 0, ∀ r : ℝ, outer P < r → r < outer P + δ → ∀ τ : ℝ,
      |τ+originalKNExteriorClockCorrection P r|≤A→|τ-originalKNExteriorClockCorrection P r|≤B→False := by
  obtain ⟨δ,d,h⟩ := kn_actual_clock_correction_runs_to_negative_infinity P (-(A+B)/2)
  refine ⟨δ,d,fun r hr hδ τ p q=>?_⟩
  have u := (abs_le.mp p).1
  have v := (abs_le.mp q).2
  have m := h r hr hδ
  linarith only [u,v,m]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_clock_correction_runs_to_negative_infinity
#print axioms EMClassification.KNConverse.kn_original_opposite_radial_clocks_separate_bounded_windows
