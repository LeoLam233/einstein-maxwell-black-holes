import TOD2_NORM_HARMONIC_ANCHORED_NEWTON_LOCAL_SPLIT_R4
import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_SOURCE_LINEAR

/-! Split one anchored potential at any receiving center, preserving its
absolute integral and its single anchor. No support or near-center
assumption is needed for the linear splitting itself. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_weighted_anchored_integrable
    (f:SpaceModel→ℝ) (δ A:ℝ) (δ0:0<δ) (δ1:δ<1) (A0:0≤A)
    (F:Measurable f) (B:∀y,|f y|≤A*normHarmonicRadius y^(-(1+δ))) (q:SpaceModel) :
    Integrable (fun y=>normActualHarmonicAnchoredKernel q y*f y) volume := by
  apply (norm_actual_harmonic_anchored_Newton_absolute_budget f δ A δ0 δ1 A0 F ?_ q).1
  intro y hy
  have D : ‖y‖≤normHarmonicRadius y := by unfold normHarmonicRadius;linarith
  rw [show -1-δ= -(1+δ) by ring]
  exact (B y).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) D (by linarith only [δ0])) A0)

theorem norm_actual_harmonic_anchored_split_any_receiving_cutoff
    (f χ:SpaceModel→ℝ) (δ A:ℝ) (δ0:0<δ) (δ1:δ<1) (A0:0≤A)
    (F:Measurable f) (B:∀y,|f y|≤A*normHarmonicRadius y^(-(1+δ)))
    (M:Measurable χ) (χ0:∀y,0≤χ y) (χ1:∀y,χ y≤1) :
    let u := fun y=>χ y*f y
    let w := fun y=>(1-χ y)*f y
    (∀y,|u y|≤A*normHarmonicRadius y^(-(1+δ))) ∧
    (∀y,|w y|≤A*normHarmonicRadius y^(-(1+δ))) ∧
    normActualHarmonicAnchoredNewton f=
      fun q=>normActualHarmonicAnchoredNewton u q+normActualHarmonicAnchoredNewton w q := by
  let u := fun y=>χ y*f y
  let w := fun y=>(1-χ y)*f y
  have U (y:SpaceModel) : |u y|≤A*normHarmonicRadius y^(-(1+δ)) := by
    rw [show u y=χ y*f y from rfl,abs_mul,abs_of_nonneg (χ0 y)]
    exact (mul_le_mul_of_nonneg_right (χ1 y) (abs_nonneg (f y))).trans (by simpa only [one_mul] using B y)
  have W (y:SpaceModel) : |w y|≤A*normHarmonicRadius y^(-(1+δ)) := by
    rw [show w y=(1-χ y)*f y from rfl,abs_mul,abs_of_nonneg (sub_nonneg.mpr (χ1 y))]
    have C : 1-χ y≤1 := by linarith only [χ0 y]
    exact (mul_le_mul_of_nonneg_right C (abs_nonneg _)).trans (by simpa only [one_mul] using B y)
  refine ⟨U,W,?_⟩
  funext q
  have Aᵤ := norm_actual_harmonic_weighted_anchored_integrable u δ A δ0 δ1 A0 (M.mul F) U q
  have A𝓌 := norm_actual_harmonic_weighted_anchored_integrable w δ A δ0 δ1 A0
    ((measurable_const.sub M).mul F) W q
  unfold normActualHarmonicAnchoredNewton
  rw [←integral_add Aᵤ A𝓌]
  refine integral_congr_ae (Eventually.of_forall fun y=>?_ )
  dsimp [u,w]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_weighted_anchored_integrable
#print axioms EMClassification.norm_actual_harmonic_anchored_split_any_receiving_cutoff
