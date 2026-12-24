import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_AXIAL_VECTOR_ITS_HEIGHT_AND_ITS_SIGNED_AZIMUTHAL_SHIFT_USE_ONE_PROPER_CARTESIAN_ISOMETRY_M30
import integration_tod3.RecoveryActualRoundAxialKilling
import integration_tod3.RecoveryActualRoundExteriorDevelopment
import integration_tod3.RecoveryActualUnmarkedDevelopmentReadsOriginalMetric

/-! A true developing Killing field of the original cone determines its
spin through its derivative. Tangency rules out a translation; the
physical curl on every level gives b, not merely |b|. The same
proper spatial frame realizes X=-a ∂φ and b=-a cos θ, and the
branch invariant is really a². -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000

theorem kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot
    (v w:SpaceModel):inner ℝ v w=dot3 v.ofLp w.ofLp := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  change w 0*v 0+w 1*v 1+w 2*v 2=v 0*w 0+v 1*w 1+v 2*w 2
  ring

theorem kn_actual_entire_radial_developed_Killing_field_determines_its_own_axis_rotation_and_b_invariant
    (c:SpaceModel) (r₀:ℝ) (r0:0≤r₀) (z:SpaceModel) (hz:z∈actualRecoveryRadialExterior c r₀)
    (Z:SpaceModel→SpaceModel) (b:SpaceModel→ℝ) (C₀:ℝ):
    let Ω:=actualRecoveryRadialExterior c r₀
    let ρ:=fun x:SpaceModel=>dist x c
    let n:=fun x:SpaceModel=>((ρ x)⁻¹ • (x-c)).ofLp
    ContDiffOn ℝ 2 Z Ω →
    (∀x∈Ω,inner ℝ (x-c) (Z x)=0) →
    (∀x∈Ω,∀v w,inner ℝ (fderiv ℝ Z x v) w+inner ℝ v (fderiv ℝ Z x w)=0) →
    (∀x∈Ω,∀v w:Tangent,dot3 (n x) v=0→dot3 (n x) w=0→
      dot3 (fderiv ℝ Z x (WithLp.toLp 2 v)).ofLp w-dot3 (fderiv ℝ Z x (WithLp.toLp 2 w)).ofLp v=
        2*b x*dot3 (n x) (cross3 v w)) →
    (∀x∈Ω,sq3 ((ρ x)⁻¹ • (Z x).ofLp)+(b x)^2=C₀) →
    ∃(v:Tangent) (a:ℝ) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel),0≤a ∧ C₀=a^2 ∧
      (actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=1 ∧
      (∀x∈Ω,(Z x).ofLp=cross3 v (x-c).ofLp ∧ b x=dot3 v (n x)) ∧
      ∀θ φ:ℝ,let m:=(R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))).ofLp
        cross3 v m=(R (WithLp.toLp 2 ((-a) • actualRoundAngularPhi θ φ))).ofLp ∧ dot3 v m= -a*Real.cos θ := by
  intro Ω ρ n Zc tangent Killing curl invariant
  have Oo:IsOpen Ω:=actual_recovery_radial_exterior_open _ _
  have conn:IsPreconnected Ω:=isPreconnected_iff_preconnectedSpace.mpr (actual_recovery_radial_exterior_preconnected c r₀ r0)
  have ax (a:Ix3) (w:SpaceModel):inner ℝ (endUnitAxis a) w=w a:=by
    rw [endUnitAxis_basis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    simp
  have K (x:SpaceModel) (hx:x∈Ω) (i j:Ix3):actualRecoveryFlatKillingSlot Z x i j+actualRecoveryFlatKillingSlot Z x j i=0:=by
    have h:=Killing x hx (endUnitAxis i) (endUnitAxis j)
    rw [real_inner_comm (endUnitAxis j) (fderiv ℝ Z x (endUnitAxis i)),ax,ax] at h
    exact h
  obtain ⟨A,t,_,skew,aff⟩:=actual_recovery_flat_Killing_is_same_affine Z Ω Oo conn z hz Zc K
  let v:=actualRecoverySkewAxis A
  obtain ⟨_,shift⟩:=actual_recovery_centered_flat_Killing_has_no_translation Z A t c Ω Oo z hz aff skew
    (fun x hx=>by rw [←kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot];exact tangent x hx)
  have f (x:SpaceModel) (hx:x∈Ω):fderiv ℝ Z x=A:=by
    have eq:Z=ᶠ[𝓝 x](fun y=>A y+t):=(Oo.eventually_mem hx).mono (fun y hy=>aff y hy)
    exact eq.fderiv_eq.trans (A.hasFDerivAt.add_const t).fderiv
  have sscale (x:SpaceModel) (hx:x∈Ω):(ρ x)⁻¹ • (Z x).ofLp=cross3 v (n x):=by
    rw [shift x hx]
    funext i
    change (ρ x)⁻¹*cross3 v (x-c).ofLp i=cross3 v ((ρ x)⁻¹ • (x-c)).ofLp i
    fin_cases i <;> simp [cross3] <;> ring
  have info (x:SpaceModel) (hx:x∈Ω):b x=dot3 v (n x) ∧ C₀=sq3 v:=by
    have rp:0<ρ x:=r0.trans_lt hx
    let t:SpaceModel:=(ρ x)⁻¹ • (x-c)
    have N:‖t‖=1:=by
      rw [show t=(ρ x)⁻¹ • (x-c) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le,←dist_eq_norm,inv_mul_cancel₀ rp.ne']
    have n1:sq3 (n x)=1:=by
      change dot3 t.ofLp t.ofLp=1
      rw [←kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot,real_inner_self_eq_norm_sq,N,one_pow]
    apply actual_round_b_is_axis_height_and_C0_is_axis_sq _ _ _ _ n1
    · intro a d pa pd
      have h:=curl x hx a d pa pd
      rw [f x hx,actual_recovery_skew_is_axial_cross A skew,actual_recovery_skew_is_axial_cross A skew] at h
      exact h
    · rw [←sscale x hx]
      exact invariant x hx
  obtain ⟨a,R,a0,sa,det,ang⟩:=kn_actual_the_same_proper_counterrotated_frame_realizes_the_original_signed_axis_height_and_true_azimuthal_field v
  exact ⟨v,a,R,a0,(info z hz).2.trans sa.symm,det,fun x hx=>⟨shift x hx,(info x hx).1⟩,ang⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_entire_radial_developed_Killing_field_determines_its_own_axis_rotation_and_b_invariant
