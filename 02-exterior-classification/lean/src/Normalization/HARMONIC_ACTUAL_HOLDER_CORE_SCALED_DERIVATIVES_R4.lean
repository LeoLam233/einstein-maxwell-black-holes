import TOD2_NORM_HARMONIC_ACTUAL_LOCAL_NEWTON_HESSIAN_PRICE_R6
import TOD2_NORM_HARMONIC_ACTUAL_COMPACT_NEWTON_CLASSICAL_HESSIAN_R6

/-! The true localized Newton core is already C² for an actual
weighted C^α source. The physical rescaling of *that same source*
preserves its trace and supplies the original moving core estimate. -/
namespace EMClassification
open Set Filter Function Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_Newton_scaled_Holder_core_Hessian_and_trace
    (χ:SpaceModel→ℝ) (χ0:∀y,|χ y|≤1)
    (Supp:∀ y,2<‖y‖→χ y=0) (α p L:ℝ) (a0:0<α) (a1:α<1) (p0:0≤p) (L0:0≤L)
    (χH:∀ y z,|χ y-χ z|≤L*‖y-z‖^α)
    (r:ℕ→ℝ) (r0:∀n,0<r n) (r1:∀n,r n≤1) (rt:Tendsto r atTop (𝓝 0)) :
    ∃ C≥0,∀ (f:SpaceModel→ℝ) (A:ℝ),0≤A →
      normWeightedHolderSource (fun y=>normActualRestWeight y^(-p))
        (fun y z=>(min (normActualRestWeight y) (normActualRestWeight z))^(-p-α)*‖y-z‖^α) A f →
      ∀ x:SpaceModel,
      let R := normActualRestScale x
      let u := normActualCenteredNewtonSource χ f x R
      let V := graphNewtonConvolution u
      ContDiff ℝ 2 V ∧
      (∀ y,graphNewtonScalarLaplace V y=u y) ∧
      actualNewtonHolderMatrixBound α (C*A*normActualRestWeight x^(-p))
        (fun z i j=>graphDir (endUnitAxis i) (graphDir (endUnitAxis j) V) (x+R • z)) := by
  obtain ⟨D,D0,DB⟩ := actualNewton_fixed_support_bounded_Holder_matrix 2 α a0 a1
  let B := (2:ℝ)^p+(2:ℝ)^(p+α)+L*(2:ℝ)^p
  refine ⟨D*B,by unfold B;positivity,?_⟩
  intro f A A0 P x R u V
  let fNorm := fun y=>χ y*f (x+R • y)
  have R0 : 0<R := norm_actual_rest_receiving_radius_pos x
  have S : tsupport fNorm⊆closedBall (0:SpaceModel) 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro y Y
    by_contra! H
    have G : 2<‖y‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using H
    exact Y (by unfold fNorm;rw [Supp _ G,zero_mul])
  have H := norm_actual_rest_scaled_local_source_uniform f χ α p A L a0.le p0 A0 L0 P χ0 χH Supp x
  have B0 : 0≤B*A*normActualRestWeight x^(-p) := by unfold B normActualRestWeight;positivity
  have N := DB fNorm _ B0 H S
  have T := norm_actual_same_compact_Holder_Newton_has_classical_Hessian fNorm 2 α _ a0 a1 B0 H S r r0 r1 rt
  have E : V ∘ normActualNewtonSpatialDilate x R=fun y=>R^2*graphNewtonConvolution fNorm y := by
    funext y
    exact (norm_actual_Newton_compact_localizer_affine_scale u x y R R0).trans (by
      rw [show (fun z=>u (x+R • z))=fNorm from
        funext (fun z=>norm_actual_centered_Newton_same_normalized_source χ f x z R R0)])
  let inverse := fun y:SpaceModel=>R⁻¹ • (y-x)
  have invC : ContDiff ℝ 2 inverse := by unfold inverse;fun_prop
  have invR (y:SpaceModel) : normActualNewtonSpatialDilate x R (inverse y)=y := by
    unfold normActualNewtonSpatialDilate inverse
    rw [smul_smul,mul_inv_cancel₀ R0.ne',one_smul]
    abel
  have VC : ContDiff ℝ 2 V := by
    have Aeq : V=(fun z=>R^2*graphNewtonConvolution fNorm (inverse z)) := by
      funext y
      have Q := congr_fun E (inverse y)
      change V (normActualNewtonSpatialDilate x R (inverse y))=
        R^2*graphNewtonConvolution fNorm (inverse y) at Q
      rwa [invR] at Q
    rw [Aeq]
    exact contDiff_const.mul (T.1.comp invC)
  have J (z:SpaceModel) (i j:Ix3) :
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) V) (x+R • z)=
        actualNewtonCompensatedHessian fNorm z i j :=
    (norm_actual_Newton_affine_same_Hessian_axis _ _ x R R0 VC T.1 E z i j).trans
      (congr_fun (T.2.1 i j) z)
  refine ⟨VC,?_,?_⟩
  · intro y
    let z := inverse y
    have Rz : x+R • z=y := invR y
    calc
      graphNewtonScalarLaplace V y=(∑i:Ix3,graphDir (endUnitAxis i)
          (graphDir (endUnitAxis i) (graphNewtonConvolution fNorm)) z) := by
        unfold graphNewtonScalarLaplace
        rw [←Rz]
        exact Finset.sum_congr rfl fun i _=>norm_actual_Newton_affine_same_Hessian_axis _ _ x R R0 VC T.1 E z i i
      _=fNorm z := T.2.2 z
      _=u y := by
        change χ z*f (x+R • z)=u y
        rw [←norm_actual_centered_Newton_same_normalized_source χ f x z R R0,Rz]
  · convert N using 1
    · ring
    · funext z i j
      exact J z i j

end
end EMClassification
#print axioms EMClassification.norm_actual_Newton_scaled_Holder_core_Hessian_and_trace
