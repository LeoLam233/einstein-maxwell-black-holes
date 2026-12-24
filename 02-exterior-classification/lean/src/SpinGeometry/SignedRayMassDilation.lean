import C30RSeatSpin.TrueRayFieldInputs
import C30RSeatSpin.SignedRadialFrame

/-! Covector vectors and the actual coframe-velocity, rather than just
the scalar flux, are converted under the genuine measured mass dilation.
The two powers of mass cancel in the angular contraction. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux C30RSeatFlux EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section

theorem the_two_signed_contractions_read_the_same_raw_physical_ray_in_either_mass_chart
    (h:SpinRealMatrix) (S:ActualPairSlot) (e X:V3) (b σ μ:ℝ) (x:SpaceModel):
    let Q:=actualSpinTheOldPairInOriginalMassUnits μ S
    dot3 (EStar Q (μ • e) b-(σ/2) • cross3 X Q.c) ((actualSpinCoframe h).mulVec x.ofLp)=
    dot3 (EStar S e b-(σ/2) • cross3 X S.c) ((actualSpinCoframe h).mulVec (μ • x).ofLp):=by
  intro Q
  obtain ⟨_,_,_,es,zs,_⟩:=actual_spin_the_dilated_pair_preserves_the_old_threshold_and_divergence_flux_vectors_and_rescales_only_the_native_first_order_fields S e X b μ
  change dot3 (EStar (actualSpinTheOldPairInOriginalMassUnits μ S) (μ • e) b-
    (σ/2) • cross3 X (actualSpinTheOldPairInOriginalMassUnits μ S).c) _=_
  rw [es,zs,smul_comm (σ/2) μ,←smul_sub]
  have fm:(μ • x).ofLp=μ • x.ofLp:=rfl
  rw [fm,Matrix.mulVec_smul]
  simp only [dot3,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
  ring

theorem the_true_log_lapse_radial_derivative_is_unchanged_after_mass_dilation
    (Λ:SpaceModel→ℝ) (μ:ℝ) (x:SpaceModel) (lp:0<Λ (μ • x))
    (dif:DifferentiableAt ℝ Λ (μ • x)):
    fderiv ℝ (Real.log ∘ (fun z:SpaceModel=>Λ (μ • z))) x x=
    fderiv ℝ (Real.log ∘ Λ) (μ • x) (μ • x):=by
  let p:=Real.log ∘ Λ
  have d:DifferentiableAt ℝ p (μ • x):=(Real.differentiableAt_log lp.ne').comp (μ • x) dif
  have dil:HasFDerivAt (fun z:SpaceModel=>μ • z) (μ • ContinuousLinearMap.id ℝ SpaceModel) x:=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul μ
  have cd:HasFDerivAt (p ∘ fun z:SpaceModel=>μ • z) ((fderiv ℝ p (μ • x)).comp (μ • ContinuousLinearMap.id ℝ SpaceModel)) x:=
    d.hasFDerivAt.comp x dil
  change fderiv ℝ (p ∘ fun z:SpaceModel=>μ • z) x x=_
  rw [cd.fderiv];rfl

#print axioms the_two_signed_contractions_read_the_same_raw_physical_ray_in_either_mass_chart
#print axioms the_true_log_lapse_radial_derivative_is_unchanged_after_mass_dilation
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin