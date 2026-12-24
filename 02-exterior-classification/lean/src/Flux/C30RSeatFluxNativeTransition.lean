import _native_ldh_flux_15.C30RSeatFluxPullback
import integration_tod3.RecoveryActualSpinCoframeOverlap

/-! The proper transition and all scalar derivative transport come from the
actual metric pullback and outgoing chart Jacobian, not electromagnetic rows. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false


theorem two_true_spatial_grams_and_their_chart_jacobian_produce_the_actual_proper_moving_triad
    (h g J:SpinRealMatrix)
    (hs:∀i j,h i j=h j i)(hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (gs:∀i j,g i j=g j i)(gp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic g v)
    (pull:g=J.transpose*h*J) (ori:0<J.det):
    ∃R:SpinRealMatrix,R.transpose*R=1 ∧ R*R.transpose=1 ∧ R.det=1 ∧
      J*actualSpinFrame g=actualSpinFrame h*R := by
  let P:=actualSpinCoframe h
  let Q:=actualSpinCoframe g
  obtain ⟨Ph,pp⟩:=actual_spin_coframe_gram_positive h hs hp
  obtain ⟨Qg,qp⟩:=actual_spin_coframe_gram_positive g gs gp
  have pg:Q.transpose*Q=J.transpose*(P.transpose*P)*J:=by
    change (actualSpinCoframe g).transpose*actualSpinCoframe g=J.transpose*((actualSpinCoframe h).transpose*actualSpinCoframe h)*J
    rw [Ph,Qg,pull]
  let R:=P*J*Q⁻¹
  obtain ⟨ort,det,co⟩:=actual_native_spatial_frame_overlap_rotation P Q J pg pp qp ori
  have rr:R*R.transpose=1:=by
    have id:R⁻¹=R.transpose:=Matrix.inv_eq_left_inv ort
    rw [←id,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det ▸ one_ne_zero))]
  obtain ⟨_,ph⟩:=actual_spin_coframe_dual_exact h hs hp
  obtain ⟨qg,_⟩:=actual_spin_coframe_dual_exact g gs gp
  refine ⟨R,ort,rr,det,?_⟩
  calc J*actualSpinFrame g=(actualSpinFrame h*P)*J*actualSpinFrame g:=by
           change _=(actualSpinFrame h*actualSpinCoframe h)*J*actualSpinFrame g;rw [ph,Matrix.one_mul]
       _=actualSpinFrame h*((P*J)*actualSpinFrame g):=by noncomm_ring
       _=actualSpinFrame h*(R*(Q*actualSpinFrame g)):=by rw [co,Matrix.mul_assoc R]
       _=actualSpinFrame h*R:=by change _= _;have qz:Q*actualSpinFrame g=1:=qg;rw [qz,Matrix.mul_one]

theorem one_actual_chart_transition_transports_any_measured_native_scalar_derivative
    (h g:SpatialCov2)(T:SpaceModel→SpaceModel)(D:SpaceModel→L[ℝ]SpaceModel)(x:SpaceModel)
    (dT:HasFDerivAt T D x)(R:SpinRealMatrix)
    (legs:actualSpatialTransferMatrix D*actualSpinFrame (g x)=actualSpinFrame (h (T x))*R)
    (v u:SpaceModel→ℝ)(germ:v=ᶠ[𝓝 x] u∘T)(du:DifferentiableAt ℝ u (T x)):
    actualNativeFrameD g v x=R.transpose *ᵥ actualNativeFrameD h u (T x) := by
  have chain:fderiv ℝ v x=(fderiv ℝ u (T x)).comp D:=germ.fderiv_eq.trans (du.hasFDerivAt.comp x dT).fderiv
  have axis:actualNativeScalarAxisDifferential v x=
      (actualSpatialTransferMatrix D).transpose *ᵥ actualNativeScalarAxisDifferential u (T x):=by
    funext i
    change (fderiv ℝ v x) (endUnitAxis i)=∑j:Ix3,actualSpatialTransferMatrix D j i*(fderiv ℝ u (T x)) (endUnitAxis j)
    rw [chain,ContinuousLinearMap.comp_apply]
    have read:=congrArg (fun z:SpaceModel=>(fderiv ℝ u (T x)) z) (sum_smul_endUnitAxis (D (endUnitAxis i)))
    rw [map_sum] at read
    simp only [map_smul,smul_eq_mul] at read
    simpa only [actual_spatial_transfer_axis] using read.symm
  have tr:=congrArg Matrix.transpose legs
  simp only [Matrix.transpose_mul] at tr
  change (actualSpinFrame (g x)).transpose *ᵥ actualNativeScalarAxisDifferential v x=
    R.transpose *ᵥ (actualSpinFrame (h (T x))).transpose *ᵥ actualNativeScalarAxisDifferential u (T x)
  rw [axis,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,tr]

#print axioms two_true_spatial_grams_and_their_chart_jacobian_produce_the_actual_proper_moving_triad
#print axioms one_actual_chart_transition_transports_any_measured_native_scalar_derivative
end
end EMClassification.Tod3.C30RSeatFlux
