import TOD2_NORM_HARMONIC_ACTUAL_GLOBAL_ORBIT_SHEAR_R3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A genuine small global triangular displacement has the same
smooth local inverse where the original correction is smooth.
At infinity the correction is not re-solved in another chart. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology NNReal
noncomputable section
set_option autoImplicit false

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def normActualRestSmallLinearCoordinate
    (D:E→L[ℝ]E) (q:ℝ≥0) (q1:q<1) (B:‖D‖≤(q:ℝ)) : E≃L[ℝ]E := by
  let A : E→L[ℝ]E:=ContinuousLinearMap.id ℝ E+D
  have DL : LipschitzWith q D := LipschitzWith.of_dist_le_mul (fun a b=>by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right B (norm_nonneg _)))
  let J:=normActualRestSpatialInverse D q q1 DL
  have E₁ : ∀y,A (J y)=y := (norm_actual_rest_spatial_inverse_two_exact_identities D q q1 DL).1
  have E₂ : ∀x,J (A x)=x := (norm_actual_rest_spatial_inverse_two_exact_identities D q q1 DL).2
  let T : E≃ₗ[ℝ]E := LinearEquiv.ofBijective A.toLinearMap
    ⟨Function.LeftInverse.injective E₂,fun y=>⟨J y,E₁ y⟩⟩
  have Tj : (T.symm:E→E)=J := by
    funext y
    exact (E₂ (T.symm y)).symm.trans (congrArg J (show A (T.symm y)=y from T.apply_symm_apply y))
  refine ⟨T,A.continuous,?_⟩
  change Continuous (T.symm:E→E)
  rw [Tj]
  exact norm_actual_rest_spatial_inverse_all_points_continuous D q q1 DL

theorem norm_actual_rest_small_linear_coordinate_explicit
    (D:E→L[ℝ]E) (q:ℝ≥0) (q1:q<1) (B:‖D‖≤(q:ℝ)) (x:E) :
    normActualRestSmallLinearCoordinate D q q1 B x=x+D x := rfl

theorem norm_actual_rest_actual_inverse_smooth_at_same_target
    (U:E→E) (q:ℝ≥0) (q1:q<1) (L:LipschitzWith q U)
    (x:E) (S:ContDiffAt ℝ ∞ U x) (B:‖fderiv ℝ U x‖≤(q:ℝ)) :
    ContDiffAt ℝ ∞ (normActualRestSpatialInverse U q q1 L) (x+U x) := by
  let F:=fun z:E=>z+U z
  let J:=normActualRestSpatialInverse U q q1 L
  let D:=fderiv ℝ U x
  let K:=normActualRestSmallLinearCoordinate D q q1 B
  have SF : ContDiffAt ℝ ∞ F x := contDiffAt_id.add S
  have DF : HasFDerivAt F (K:E→L[ℝ]E) x := by
    have H := (hasFDerivAt_id (𝕜:=ℝ) x).add ((S.differentiableAt (by simp)).hasFDerivAt)
    have E : (K:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E+D := by
      ext y
      rfl
    rwa [E]
  let m := SF.toOpenPartialHomeomorph F DF (by simp)
  have T : F x∈m.target := SF.image_mem_toOpenPartialHomeomorph_target DF (by simp)
  have I : (m.symm:E→E)=ᶠ[𝓝 (F x)] J := by
    refine (show ∀ᶠ y in 𝓝 (F x),y∈m.target from m.open_target.mem_nhds T).mono ?_
    intro y Y
    have Y1 : F (m.symm y)=y := m.right_inv Y
    have Y2 : J (F (m.symm y))=m.symm y :=
      (norm_actual_rest_spatial_inverse_two_exact_identities U q q1 L).2 (m.symm y)
    rwa [Y1,eq_comm] at Y2
  have C := SF.to_localInverse DF (by simp)
  change ContDiffAt ℝ ∞ (m.symm:E→E) (F x) at C
  exact C.congr_of_eventuallyEq I.symm

end
end EMClassification
#print axioms EMClassification.normActualRestSmallLinearCoordinate
#print axioms EMClassification.norm_actual_rest_actual_inverse_smooth_at_same_target

