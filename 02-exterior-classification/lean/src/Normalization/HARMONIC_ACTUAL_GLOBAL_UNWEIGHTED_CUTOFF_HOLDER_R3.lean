import TOD2_NORM_HARMONIC_ACTUAL_LOCAL_NEWTON_HESSIAN_PRICE_R6
import TOD2_NORM_HARMONIC_ACTUAL_WEIGHTED_TWO_POINT_GLOBAL_R2
import TOD2_NORM_HARMONIC_ACTUAL_COMPACT_NEWTON_WITH_GRADIENT

/-! At any fixed original receiving center the literal cutoff
source is globally Hölder and compact. No uniform cutoff norm
is asserted in this unscaled lemma; the uniform estimate is the
separate moving-core Hessian receipt. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem norm_actual_Holder_price_implies_global_scalar_Holder
    (f:SpaceModel→ℝ) (p α A:ℝ) (P0:0≤p) (a0:0≤α) (A0:0≤A)
    (H:NormHarmonicSourcePrice p α A f) :
    actualNewtonScalarHolderBound α A f := by
  have H' := norm_actual_harmonic_uncapped_source_price p α A f A0 H
  have R (x:SpaceModel) : 1≤normHarmonicRadius x := by unfold normHarmonicRadius;linarith [norm_nonneg x]
  have T (r b:ℝ) (r0:1≤r) (b0:b≤0) : r^b≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one r0 b0
  refine ⟨fun x=>(H.1 x).trans ?_,?_⟩
  · simpa only [normHarmonicPower,mul_one] using mul_le_mul_of_nonneg_left (T _ _ (R x) (neg_nonpos.mpr P0)) A0
  · intro x y
    refine (H'.2 x y).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (T _ _ (le_min (R x) (R y)) (by linarith only [P0,a0]))
      (Real.rpow_nonneg (norm_nonneg _) _)) A0).trans_eq ?_
    rw [one_mul]

theorem norm_actual_original_center_cutoff_compact_Holder
    (χ f:SpaceModel→ℝ) (x:SpaceModel) (R α A L:ℝ) (R0:0<R) (_a0:0≤α)
    (A0:0≤A) (L0:0≤L)
    (χ0:∀y,|χ y|≤1) (Supp:∀ y,2<‖y‖→χ y=0)
    (χH:∀y z,|χ y-χ z|≤L*‖y-z‖^α)
    (F:actualNewtonScalarHolderBound α A f) :
    let u := normActualCenteredNewtonSource χ f x R
    ∃ C≥0,actualNewtonScalarHolderBound α C u ∧
      tsupport u⊆closedBall (0:SpaceModel) (‖x‖+2*R) := by
  let u := normActualCenteredNewtonSource χ f x R
  let k := fun y:SpaceModel=>χ (R⁻¹ • (y-x))
  let B := A*(1+L*(R⁻¹)^α)
  have I : 0≤(R⁻¹)^α := Real.rpow_nonneg (inv_nonneg.mpr R0.le) _
  have BA : A≤B := by
    unfold B
    nlinarith only [mul_nonneg L0 I,mul_nonneg A0 (mul_nonneg L0 I)]
  have kH (y z:SpaceModel) : |k y-k z|≤(L*(R⁻¹)^α)*‖y-z‖^α := by
    have E : R⁻¹ • (y-x)-R⁻¹ • (z-x)=R⁻¹ • (y-z) := by rw [←smul_sub];congr 1;abel
    exact (χH (R⁻¹ • (y-x)) (R⁻¹ • (z-x))).trans_eq (by
      rw [E,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),
        Real.mul_rpow (inv_nonneg.mpr R0.le) (norm_nonneg _),mul_assoc])
  refine ⟨B,A0.trans BA,⟨?_,?_⟩,?_⟩
  · intro y
    calc
      |u y|=|k y| * |f y| := abs_mul _ _
      _≤1*A := mul_le_mul (χ0 _) (F.1 y) (abs_nonneg _) zero_le_one
      _≤B := by rwa [one_mul]
  · intro y z
    have H : u y-u z=k y*(f y-f z)+(k y-k z)*f z := by
      change k y*f y-k z*f z=_
      ring
    rw [H]
    calc
      _≤|k y*(f y-f z)|+|(k y-k z)*f z| := abs_add_le _ _
      _≤1*(A*‖y-z‖^α)+(L*(R⁻¹)^α*‖y-z‖^α)*A := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (χ0 _) (F.2 y z) (abs_nonneg _) zero_le_one)
          (mul_le_mul (kH y z) (F.1 z) (abs_nonneg _) (by positivity))
      _=_ := by unfold B;ring
  · apply closure_minimal _ isClosed_closedBall
    intro y Y
    by_contra! A
    have K : ‖x‖+2*R<‖y‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using A
    have E : 2*R<‖y-x‖ := by
      have Q := norm_add_le (y-x) x
      rw [sub_add_cancel] at Q
      linarith only [Q,K]
    have h : 2<‖R⁻¹ • (y-x)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R0.le),←div_eq_inv_mul]
      exact (lt_div_iff₀ R0).mpr E
    exact Y (by simp only [normActualCenteredNewtonSource,Supp _ h,zero_mul])

end
end EMClassification
#print axioms EMClassification.norm_actual_Holder_price_implies_global_scalar_Holder
#print axioms EMClassification.norm_actual_original_center_cutoff_compact_Holder
