import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace EMClassification.Tod4
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ang" => ℝ × ℝ
local notation "TZ" => ℝ × Ang
local notation "Form" => Ang →L[ℝ] Ang →L[ℝ] ℝ

private theorem sameTimePathDerivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (v : ℝ → E) (s : ℝ) (J : E →L[ℝ] F) (u : E)
    (Dg : HasFDerivAt g J (v s)) (Dv : HasDerivAt v u s) :
    HasDerivAt (fun t => g (v t)) (J u) s := by
  have H := (Dg.comp s Dv.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun t : ℝ => g (v t)) (J ((1 : ℝ) • u)) s at H
  simpa only [one_smul] using H

def c30rTod5NativeWrittenAngularVelocity (φ : TZ → Ang) (y : Ang) : Ang :=
  fderiv ℝ φ (0,y) (1,0)

/-- In one actual smooth angular chart, differentiating the time-indexed
pullback of the same positive metric gives its full Killing identity.
This uses the mixed second derivative of the actual action, so no
independent assignment of a velocity derivative is made. Taking
(v,w) to be the two chart basis vectors gives precisely rows 00, 01, 11. -/
theorem c30rTod5_the_same_jointly_smooth_angular_isometry_pays_its_actual_killing_row_on_every_pair_of_chart_vectors
    (φ : TZ → Ang) (γ : Ang → Form) (z v w : Ang)
    (φC : ContDiffAt ℝ 2 φ (0,z)) (γC : DifferentiableAt ℝ γ z)
    (id₀ : (fun y : Ang => φ (0,y)) =ᶠ[𝓝 z] id)
    (preserved : ∀ᶠ t : ℝ in 𝓝 0,
      γ (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w)) = γ z v w) :
    let V := c30rTod5NativeWrittenAngularVelocity φ
    (fderiv ℝ γ z (V z)) v w +
      γ z (fderiv ℝ V z v) w + γ z v (fderiv ℝ V z w) = 0 := by
  intro V
  let H := (0 : Ang →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Ang)
  let J := fderiv ℝ φ (0,z)
  let dJ := fderiv ℝ (fderiv ℝ φ) (0,z)
  have φD : HasFDerivAt φ J (0,z) :=
    (φC.differentiableAt (by norm_num)).hasFDerivAt
  have S : ContDiffAt ℝ 1 (fderiv ℝ φ) (0,z) :=
    φC.fderiv_right (by norm_num [minSmoothness])
  have φDD : HasFDerivAt (fderiv ℝ φ) dJ (0,z) :=
    (S.differentiableAt (by norm_num)).hasFDerivAt
  have J₀ (a : Ang) : J (0,a) = a := by
    have read : HasFDerivAt (fun y : Ang => φ (0,y)) (J.comp H) z :=
      φD.comp z H.hasFDerivAt
    have basis : HasFDerivAt (fun y : Ang => φ (0,y)) (ContinuousLinearMap.id ℝ Ang) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq id₀
    exact congrArg (fun W : Ang →L[ℝ] Ang => W a) (read.unique basis)
  have p₀ : φ (0,z) = z := id₀.self_of_nhds
  have time : HasDerivAt (fun t : ℝ => (t,z)) (1,0) 0 := by
    have eq : (fun t : ℝ => (t,z)) = (fun t : ℝ => ((0 : ℝ),z) + t • ((1 : ℝ),(0 : Ang))) := by
      funext t
      apply Prod.ext <;> simp [Prod.smul_mk]
    rw [eq]
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ),(0 : Ang))).const_add ((0 : ℝ),z))
  have dF : HasDerivAt (fun t : ℝ => φ (t,z)) (V z) 0 :=
    φD.comp_hasDerivAt_of_eq 0 time rfl
  have dtJ : HasDerivAt (fun t : ℝ => fderiv ℝ φ (t,z)) (dJ (1,0)) 0 :=
    φDD.comp_hasDerivAt_of_eq 0 time rfl
  let ev : (TZ →L[ℝ] Ang) →L[ℝ] Ang := ContinuousLinearMap.apply ℝ Ang ((1 : ℝ), (0 : Ang))
  have dV : HasFDerivAt V (ev.comp (dJ.comp H)) z :=
    ev.hasFDerivAt.comp z (φDD.comp z H.hasFDerivAt)
  have mixed (a : Ang) : dJ (1,0) (0,a) = fderiv ℝ V z a := by
    have S : IsSymmSndFDerivAt ℝ φ (0,z) :=
      φC.isSymmSndFDerivAt (by norm_num [minSmoothness])
    rw [dV.fderiv]
    exact S.eq ((1 : ℝ),(0 : Ang)) ((0 : ℝ),a)
  have Jtime (a : Ang) : HasDerivAt (fun t : ℝ => fderiv ℝ φ (t,z) (0,a))
      (fderiv ℝ V z a) 0 := by
    rw [←mixed a]
    simpa only [map_zero,add_zero] using
      dtJ.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ),a))
  have dG₀ : HasFDerivAt γ (fderiv ℝ γ z) (φ ((0 : ℝ),z)) := by
    rw [p₀]
    exact γC.hasFDerivAt
  have dG : HasDerivAt (fun t : ℝ => γ (φ (t,z))) (fderiv ℝ γ z (V z)) 0 :=
    sameTimePathDerivative (E := Ang) (F := Form)
      γ (fun t : ℝ => φ (t,z)) 0 (fderiv ℝ γ z) (V z) dG₀ dF
  have gIsometryDifferentiated := (dG.clm_apply (Jtime v)).clm_apply (Jtime w)
  have gConstant :
      HasDerivAt (fun t : ℝ => γ (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (γ z v w)).congr_of_eventuallyEq preserved
  have eq := gIsometryDifferentiated.unique gConstant
  have jv : fderiv ℝ φ ((0 : ℝ),z) ((0 : ℝ),v) = v := J₀ v
  have jw : fderiv ℝ φ ((0 : ℝ),z) ((0 : ℝ),w) = w := J₀ w
  simpa only [p₀,jv,jw,add_apply] using eq

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_jointly_smooth_angular_isometry_pays_its_actual_killing_row_on_every_pair_of_chart_vectors