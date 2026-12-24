import integration_tod3.StationaryPrimitivePoincare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Normalize the actual radial primitive without assuming a global
period kills it. In a stationary flowbox Θ is basic under the time
projection on each copy of its spatial radial segment. The time slot
of its full radial primitive is therefore basic. An exact adjustment
sets w(T)=1−D and does not change dw. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gaugeTimeProjection (τ : E→L[ℝ] ℝ) (T : E) : E→L[ℝ] E :=
  ContinuousLinearMap.id ℝ E-τ.smulRight T

theorem gaugeTimeProjection_slot (τ : E→L[ℝ] ℝ) (T x : E) :
    gaugeTimeProjection τ T x=x-τ x • T := by
  simp only [gaugeTimeProjection,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]

theorem gaugeTimeProjection_Killing (τ : E→L[ℝ] ℝ) (T : E) (hτ : τ T=1) :
    gaugeTimeProjection τ T T=0 := by rw [gaugeTimeProjection_slot,hτ,one_smul,sub_self]

theorem actual_radial_time_is_basic
    (B : E→TwoCLM E) (o x T : E) (τ : E→L[ℝ] ℝ)
    (hI : IntervalIntegrable (thetaKernel B o x) volume (0:ℝ) 1)
    (hJ : IntervalIntegrable (thetaKernel B o (gaugeTimeProjection τ T x)) volume (0:ℝ) 1)
    (fixed : ∀ t∈Icc (0:ℝ) 1, B (thetaRay o x t)=B (thetaRay o (gaugeTimeProjection τ T x) t))
    (sk : ∀ t∈Icc (0:ℝ) 1, B (thetaRay o x t) T T=0) :
    actualRadialOne B o x T=actualRadialOne B o (gaugeTimeProjection τ T x) T := by
  let L := ContinuousLinearMap.apply ℝ ℝ T
  change L (∫ t in (0:ℝ)..1,thetaKernel B o x t)=
    L (∫ t in (0:ℝ)..1,thetaKernel B o (gaugeTimeProjection τ T x) t)
  rw [←L.intervalIntegral_comp_comm hI,←L.intervalIntegral_comp_comm hJ]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  unfold L thetaKernel
  simp only [ContinuousLinearMap.apply_apply,smul_apply,smul_eq_mul]
  change t*(B (thetaRay o x t) (x-o) T)=
    t*(B (thetaRay o (gaugeTimeProjection τ T x) t) (gaugeTimeProjection τ T x-o) T)
  rw [←fixed t ht,gaugeTimeProjection_slot]
  have e : x-τ x • T-o=(x-o)-τ x • T := by abel
  rw [e]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    sk t ht,mul_zero,sub_zero]

def timeNormalizedPrimitive
    (W : E→E→L[ℝ] ℝ) (τ : E→L[ℝ] ℝ) (ψ : E→ℝ) (x : E) : E→L[ℝ] ℝ :=
  W x+fderiv ℝ (fun y=>τ y*ψ y) x

theorem actual_time_normalization_exact
    (W : E→E→L[ℝ] ℝ) (τ : E→L[ℝ] ℝ) (D ψ : E→ℝ)
    (x T : E) (hτ : τ T=1)
    (hψ : DifferentiableAt ℝ ψ x)
    (basic : fderiv ℝ ψ x T=0)
    (read : ψ x=1-D x-W x T) :
    timeNormalizedPrimitive W τ ψ x T=1-D x := by
  have hD : HasFDerivAt (fun y=>τ y*ψ y) _ x := τ.hasFDerivAt.mul hψ.hasFDerivAt
  unfold timeNormalizedPrimitive
  rw [add_apply,hD.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,hτ,basic,read]
  ring

theorem actual_time_normalization_same_curl
    (W : E→E→L[ℝ] ℝ) (τ : E→L[ℝ] ℝ) (ψ : E→ℝ) (x u v : E)
    (hdW : DifferentiableAt ℝ W x)
    (hdψ : ContDiffAt ℝ 2 ψ x) :
    fderiv ℝ (timeNormalizedPrimitive W τ ψ) x u v-
      fderiv ℝ (timeNormalizedPrimitive W τ ψ) x v u =
      fderiv ℝ W x u v-fderiv ℝ W x v u := by
  let H : E→ℝ := fun y=>τ y*ψ y
  have h : ContDiffAt ℝ 2 H x := τ.contDiff.contDiffAt.mul hdψ
  have hf : ContDiffAt ℝ 1 (fderiv ℝ H) x := h.fderiv_right (m:=1) (by decide)
  have hd : HasFDerivAt (timeNormalizedPrimitive W τ ψ)
      (fderiv ℝ W x+fderiv ℝ (fderiv ℝ H) x) x :=
    hdW.hasFDerivAt.add (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [hd.fderiv]
  have hh := h.isSymmSndFDerivAt (by simp) u v
  simp only [add_apply,hh]
  ring

theorem actual_basic_derivative_through_projection
    (τ : E→L[ℝ] ℝ) (f : E→ℝ) (x T : E)
    (hτ : τ T=1) (hf : DifferentiableAt ℝ f (gaugeTimeProjection τ T x))
    (hg : f =ᶠ[𝓝 x] (fun y=>f (gaugeTimeProjection τ T y))) :
    fderiv ℝ f x T=0 := by
  let Q := gaugeTimeProjection τ T
  have H : HasFDerivAt (fun y=>f (Q y)) ((fderiv ℝ f (Q x)).comp Q) x :=
    HasFDerivAt.comp (f:=fun y=>Q y) (g:=f) x hf.hasFDerivAt Q.hasFDerivAt
  rw [hg.fderiv_eq,H.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (Q x) (gaugeTimeProjection τ T T)=0
  rw [gaugeTimeProjection_Killing τ T hτ,map_zero]

#print axioms actual_radial_time_is_basic
#print axioms actual_time_normalization_exact
#print axioms actual_time_normalization_same_curl
#print axioms actual_basic_derivative_through_projection
end
end EMClassification.Tod3.StationaryPrimitive

