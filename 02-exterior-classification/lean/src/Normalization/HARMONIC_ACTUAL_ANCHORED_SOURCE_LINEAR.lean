import TOD2_NORM_ACTUAL_HARMONIC_WEIGHTED_PERTURBATION
import TOD4_SCHAUDER_ACTUAL_NEWTON_FIXED_POINT_FROM_SOURCE_R2

/-! The same anchored Newton integral, actually linear on the
non-L¹ weighted Hölder source class of the original harmonic solve.
Unweighted measurability and absolute integrability are proved here. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_weighted_source_continuous
    (f:SpaceModel→ℝ) (p η A:ℝ) (p0:0≤p) (η0:0<η) (A0:0≤A)
    (F:NormHarmonicSourcePrice p η A f) : Continuous f := by
  apply actualNewton_scalarHolder_continuous f η A η0
  intro x y
  let ρ := min (normHarmonicRadius x) (normHarmonicRadius y)
  have a (z:SpaceModel) : 1≤normHarmonicRadius z := by
    unfold normHarmonicRadius
    linarith only [norm_nonneg z]
  have hρ : 1≤ρ := le_min (a x) (a y)
  have k := F.2 x y
  have hh : ρ^(-p)≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hρ (neg_nonpos.mpr p0)
  have ρ0 : 0<ρ := zero_lt_one.trans_le hρ
  have l : ‖x-y‖/ρ≤‖x-y‖ := (div_le_iff₀ ρ0).2
    (by nlinarith only [mul_nonneg (norm_nonneg (x-y)) (sub_nonneg.mpr hρ)])
  have v : min (1:ℝ) ((‖x-y‖/ρ)^η)≤‖x-y‖^η :=
    (min_le_right _ _).trans (Real.rpow_le_rpow (by positivity) l η0.le)
  have H : normHarmonicPairPower p η x y≤‖x-y‖^η := by
    change ρ^(-p)*min 1 ((‖x-y‖/ρ)^η)≤_
    exact (mul_le_mul hh v (le_min zero_le_one (Real.rpow_nonneg (by positivity) _)) zero_le_one).trans_eq
      (one_mul _)
  exact k.trans (mul_le_mul_of_nonneg_left H A0)

theorem norm_actual_harmonic_weighted_anchor_absolute_integrable
    (f:SpaceModel→ℝ) (δ η A:ℝ) (δ0:0<δ) (δ1:δ<1) (η0:0<η) (A0:0≤A)
    (F:NormHarmonicSourcePrice (1+δ) η A f) (x:SpaceModel) :
    Integrable (fun y=>normActualHarmonicAnchoredKernel x y*f y) volume := by
  have c := norm_actual_harmonic_weighted_source_continuous f (1+δ) η A (by linarith) η0 A0 F
  have H (y:SpaceModel) (Y:y≠0) : |f y|≤A*‖y‖^(-1-δ) := by
    have I := F.1 y
    have R : ‖y‖≤normHarmonicRadius y := by unfold normHarmonicRadius;linarith
    have U := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr Y) R (by linarith : -(1+δ)≤0)
    exact I.trans (by
      rw [show (-1:ℝ)-δ= -(1+δ) by ring]
      exact mul_le_mul_of_nonneg_left U A0)
  exact (norm_actual_harmonic_anchored_Newton_absolute_budget f δ A δ0 δ1 A0 c.measurable H x).1

theorem norm_actual_harmonic_weighted_anchor_sub_same_integral
    (f g:SpaceModel→ℝ) (δ η A B:ℝ) (δ0:0<δ) (δ1:δ<1) (η0:0<η)
    (A0:0≤A) (B0:0≤B) (F:NormHarmonicSourcePrice (1+δ) η A f)
    (G:NormHarmonicSourcePrice (1+δ) η B g) :
    normActualHarmonicAnchoredNewton (f-g)=
      normActualHarmonicAnchoredNewton f-normActualHarmonicAnchoredNewton g := by
  funext x
  have Fi := norm_actual_harmonic_weighted_anchor_absolute_integrable f δ η A δ0 δ1 η0 A0 F x
  have Gi := norm_actual_harmonic_weighted_anchor_absolute_integrable g δ η B δ0 δ1 η0 B0 G x
  unfold normActualHarmonicAnchoredNewton
  simpa only [Pi.sub_apply,mul_sub] using integral_sub Fi Gi

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_weighted_source_continuous
#print axioms EMClassification.norm_actual_harmonic_weighted_anchor_absolute_integrable
#print axioms EMClassification.norm_actual_harmonic_weighted_anchor_sub_same_integral
