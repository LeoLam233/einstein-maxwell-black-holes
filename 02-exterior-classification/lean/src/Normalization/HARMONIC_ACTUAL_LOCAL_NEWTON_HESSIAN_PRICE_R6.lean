import TOD2_NORM_HARMONIC_ACTUAL_WEIGHTED_LOCAL_SOURCE_R2
import TOD2_NORM_HARMONIC_TRUE_NEWTON_AFFINE_SCALE_R3

/-! The real compact cutoff seen from an arbitrary receiving point.
Its weighted Hessian is that of the same volume convolution, not an
independently estimated or recentered potential. -/
namespace EMClassification
open Set Filter Function Metric Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def normActualCenteredNewtonSource
    (χ f:SpaceModel→ℝ) (x:SpaceModel) (R:ℝ) (y:SpaceModel) : ℝ :=
  χ (R⁻¹ • (y-x))*f y

theorem norm_actual_centered_Newton_same_normalized_source
    (χ f:SpaceModel→ℝ) (x z:SpaceModel) (R:ℝ) (P:0<R) :
    normActualCenteredNewtonSource χ f x R (x+R • z)=χ z*f (x+R • z) := by
  unfold normActualCenteredNewtonSource
  rw [show x+R • z-x=R • z by abel,smul_smul,inv_mul_cancel₀ P.ne',one_smul]

theorem norm_actual_centered_Newton_compact_support
    (χ f:SpaceModel→ℝ) (x:SpaceModel) (R:ℝ) (P:0<R)
    (S:∀ y,2<‖y‖→χ y=0) :
    HasCompactSupport (normActualCenteredNewtonSource χ f x R) := by
  apply (isCompact_closedBall x (2*R)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro y Y
  by_contra! H
  have G : 2*R<‖y-x‖ := by simpa only [mem_closedBall,dist_eq_norm,not_le] using H
  have X : 2<‖R⁻¹ • (y-x)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr P.le),←div_eq_inv_mul]
    exact (lt_div_iff₀ P).mpr G
  exact Y (by simp only [normActualCenteredNewtonSource,S _ X,zero_mul])

theorem norm_actual_Newton_scaled_same_core_Hessian_uniform
    (χ:SpaceModel→ℝ) (χS:ContDiff ℝ ∞ χ) (χ0:∀y,|χ y|≤1)
    (Supp:∀ y,2<‖y‖→χ y=0) (α p L:ℝ) (a0:0<α) (a1:α<1) (p0:0≤p) (L0:0≤L)
    (χH:∀ y z,|χ y-χ z|≤L*‖y-z‖^α) :
    ∃ C≥0,∀ (f:SpaceModel→ℝ),ContDiff ℝ ∞ f → ∀ (A:ℝ),0≤A →
      normWeightedHolderSource (fun y=>normActualRestWeight y^(-p))
        (fun y z=>(min (normActualRestWeight y) (normActualRestWeight z))^(-p-α)*‖y-z‖^α) A f →
      ∀ x:SpaceModel,
      let R := normActualRestScale x
      let u := normActualCenteredNewtonSource χ f x R
      actualNewtonHolderMatrixBound α (C*A*normActualRestWeight x^(-p))
        (fun z i j=>graphDir (endUnitAxis i) (graphDir (endUnitAxis j)
          (graphNewtonConvolution u)) (x+R • z)) := by
  obtain ⟨D,D0,DB⟩ := actualNewton_fixed_support_bounded_Holder_matrix 2 α a0 a1
  let B := (2:ℝ)^p+(2:ℝ)^(p+α)+L*(2:ℝ)^p
  refine ⟨D*B,by unfold B;positivity,?_⟩
  intro f F A A0 P x R u
  let fNorm := fun y=>χ y*f (x+R • y)
  have R0 : 0<R := norm_actual_rest_receiving_radius_pos x
  have Uc : ContDiff ℝ ∞ u := by
    have V : ContDiff ℝ ∞ (fun y:SpaceModel=>R⁻¹ • (y-x)) := by fun_prop
    exact (χS.comp V).mul F
  have Vc : ContDiff ℝ ∞ fNorm := by
    have V : ContDiff ℝ ∞ (fun y:SpaceModel=>x+R • y) := by fun_prop
    exact χS.mul (F.comp V)
  have K := norm_actual_centered_Newton_compact_support χ f x R R0 Supp
  have S : tsupport fNorm⊆closedBall (0:SpaceModel) 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro y Y
    by_contra! H
    have G : 2<‖y‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using H
    exact Y (by unfold fNorm;rw [Supp _ G,zero_mul])
  have KNorm : HasCompactSupport fNorm := (isCompact_closedBall (0:SpaceModel) 2).of_isClosed_subset
    isClosed_closure S
  have H := norm_actual_rest_scaled_local_source_uniform f χ α p A L a0.le p0 A0 L0 P χ0 χH Supp x
  have N := DB fNorm (B*A*normActualRestWeight x^(-p)) (by unfold B normActualRestWeight;positivity) H S
  have E : graphNewtonConvolution u ∘ normActualNewtonSpatialDilate x R=
      fun y=>R^2*graphNewtonConvolution fNorm y := by
    funext y
    exact (norm_actual_Newton_compact_localizer_affine_scale u x y R R0).trans (by
      rw [show (fun z=>u (x+R • z))=fNorm from
        funext (fun z=>norm_actual_centered_Newton_same_normalized_source χ f x z R R0)])
  have J (z:SpaceModel) (i j:Ix3) :
    graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (graphNewtonConvolution u)) (x+R • z)=
      actualNewtonCompensatedHessian fNorm z i j :=
    (norm_actual_Newton_affine_same_Hessian_axis _ _ x R R0
      ((actualNewton_convolution_smooth u K Uc).of_le (by simp))
      ((actualNewton_convolution_smooth fNorm KNorm Vc).of_le (by simp)) E z i j).trans
      (actualNewton_convolution_Hessian_same_source fNorm Vc KNorm z i j)
  convert N using 1
  · ring
  · funext z i j
    exact J z i j

end
end EMClassification
#print axioms EMClassification.norm_actual_centered_Newton_same_normalized_source
#print axioms EMClassification.norm_actual_centered_Newton_compact_support
#print axioms EMClassification.norm_actual_Newton_scaled_same_core_Hessian_uniform
