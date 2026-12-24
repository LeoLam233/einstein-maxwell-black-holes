import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! Actual Fréchet calculus of the degree-two radial homotopy.
This is the local primitive of the transformed Θ, not an imposed
vanishing period on the exterior. The source integrand is genuinely
differentiated on the same ray in both the space and radial slots. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Filter
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev TwoCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E→L[ℝ] E→L[ℝ] ℝ

def thetaRay (o x : E) (t : ℝ) : E := o+t • (x-o)

def thetaKernel (B : E→TwoCLM E) (o x : E) (t : ℝ) : E→L[ℝ] ℝ :=
  t • (B (thetaRay o x t) (x-o))

def thetaKernelD (B : E→TwoCLM E) (o x : E) (t : ℝ) : E→L[ℝ] E→L[ℝ] ℝ :=
  t • (((ContinuousLinearMap.apply ℝ (E→L[ℝ] ℝ) (x-o)).comp
    ((fderiv ℝ B (thetaRay o x t)).comp (t • ContinuousLinearMap.id ℝ E)))+
    B (thetaRay o x t))

theorem actual_form_pair_hasFDerivAt (B : E→TwoCLM E) (x u v : E)
    (hd : DifferentiableAt ℝ B x) :
    HasFDerivAt (fun y=>B y u v)
      (((ContinuousLinearMap.apply ℝ ℝ v).comp
         (ContinuousLinearMap.apply ℝ (E→L[ℝ] ℝ) u)).comp (fderiv ℝ B x)) x := by
  have hu : HasFDerivAt (fun _ : E=>u) 0 x := hasFDerivAt_const (𝕜:=ℝ) u x
  have hv : HasFDerivAt (fun _ : E=>v) 0 x := hasFDerivAt_const (𝕜:=ℝ) v x
  have hd0 := hd.hasFDerivAt
  have h1 := hd0.clm_apply hu
  have h2 := h1.clm_apply hv
  convert h2 using 1
  ext a
  simp

theorem actual_form_derivative_skew (B : E→TwoCLM E) (x : E)
    (hd : DifferentiableAt ℝ B x)
    (hs : ∀ᶠ y in 𝓝 x,∀ u v,B y u v= -B y v u)
    (a u v : E) :
    fderiv ℝ B x a u v = - fderiv ℝ B x a v u := by
  have e : (fun y=>B y u v) =ᶠ[𝓝 x] (fun y=> -B y v u) :=
    hs.mono (fun _ h=>h u v)
  have h₀ := (actual_form_pair_hasFDerivAt B x u v hd).fderiv
  have h₁ := (actual_form_pair_hasFDerivAt B x v u hd).neg.fderiv
  change fderiv ℝ (fun y=> -B y v u) x = _ at h₁
  rw [e.fderiv_eq,h₁] at h₀
  exact (congrArg (fun C : E→L[ℝ] ℝ=>C a) h₀).symm

theorem actual_thetaKernel_derivative (B : E→TwoCLM E) (o x : E) (t : ℝ)
    (hd : DifferentiableAt ℝ B (thetaRay o x t)) :
    HasFDerivAt (fun y=>thetaKernel B o y t) (thetaKernelD B o x t) x := by
  have hsub : HasFDerivAt (fun y : E=>y-o) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).sub_const o
  have hray : HasFDerivAt (fun y=>thetaRay o y t) (t • ContinuousLinearMap.id ℝ E) x := by
    exact (hsub.const_smul t).const_add o
  have hBd : HasFDerivAt B (fderiv ℝ B (thetaRay o x t)) (thetaRay o x t) := hd.hasFDerivAt
  have hB : HasFDerivAt (fun y=>B (thetaRay o y t))
      ((fderiv ℝ B (thetaRay o x t)).comp (t • ContinuousLinearMap.id ℝ E)) x := HasFDerivAt.comp (f:=fun y=>thetaRay o y t) (g:=B) x hBd hray
  have hK := (hB.clm_apply hsub).const_smul t
  change HasFDerivAt (fun y=>thetaKernel B o y t) _ x at hK
  convert hK using 1
  ext u v
  simp [thetaKernelD,ContinuousLinearMap.comp_apply,add_comm]

theorem actual_thetaKernel_spatial_read (B : E→TwoCLM E) (o x u v : E) (t : ℝ) :
    thetaKernelD B o x t u v =
      t^2*fderiv ℝ B (thetaRay o x t) u (x-o) v+t*B (thetaRay o x t) u v := by
  simp [thetaKernelD,ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

theorem actual_thetaKernel_curl_read (B : E→TwoCLM E) (o x u v : E) (t : ℝ)
    (hd : DifferentiableAt ℝ B (thetaRay o x t))
    (hs : ∀ᶠ y in 𝓝 (thetaRay o x t),∀ u v,B y u v= -B y v u)
    (hc : ∀ a b c, fderiv ℝ B (thetaRay o x t) a b c+
      fderiv ℝ B (thetaRay o x t) b c a+fderiv ℝ B (thetaRay o x t) c a b=0) :
    thetaKernelD B o x t u v-thetaKernelD B o x t v u =
      2*t*B (thetaRay o x t) u v+t^2*fderiv ℝ B (thetaRay o x t) (x-o) u v := by
  have H := hc u (x-o) v
  rw [actual_form_derivative_skew B _ hd hs (x-o) v u,
    actual_form_derivative_skew B _ hd hs v u (x-o)] at H
  rw [actual_thetaKernel_spatial_read,actual_thetaKernel_spatial_read,
    hs.self_of_nhds v u]
  linear_combination t^2*H

theorem actual_thetaKernel_radial_trace_derivative (B : E→TwoCLM E) (o x u v : E) (t : ℝ)
    (hd : DifferentiableAt ℝ B (thetaRay o x t))
    (hs : ∀ᶠ y in 𝓝 (thetaRay o x t),∀ u v,B y u v= -B y v u)
    (hc : ∀ a b c, fderiv ℝ B (thetaRay o x t) a b c+
      fderiv ℝ B (thetaRay o x t) b c a+fderiv ℝ B (thetaRay o x t) c a b=0) :
    HasDerivAt (fun q=>q^2*B (thetaRay o x q) u v)
      (thetaKernelD B o x t u v-thetaKernelD B o x t v u) t := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ (x-o)
  have hray : HasDerivAt (fun q=>thetaRay o x q) (x-o) t := by
    have hAA : HasFDerivAt (fun q=>A q) A t := A.hasFDerivAt
    have hR : HasDerivAt (fun q=>q • (x-o)) (x-o) t := by
      simpa only [A,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hAA.hasDerivAt
    exact hR.const_add o
  have hf : HasDerivAt (fun q=>B (thetaRay o x q) u v)
      (fderiv ℝ B (thetaRay o x t) (x-o) u v) t :=
    HasFDerivAt.comp_hasDerivAt (f:=fun q=>thetaRay o x q) t
      (actual_form_pair_hasFDerivAt B (thetaRay o x t) u v hd) hray
  have hpow : HasDerivAt (fun q : ℝ=>q^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  have hprod : HasDerivAt (fun q=>q^2*B (thetaRay o x q) u v)
      (2*t*B (thetaRay o x t) u v+t^2*fderiv ℝ B (thetaRay o x t) (x-o) u v) t :=
    hpow.mul hf
  rw [actual_thetaKernel_curl_read B o x u v t hd hs hc]
  exact hprod

#print axioms actual_form_derivative_skew
#print axioms actual_thetaKernel_derivative
#print axioms actual_thetaKernel_curl_read
#print axioms actual_thetaKernel_radial_trace_derivative
end
end EMClassification.Tod3.StationaryPrimitive

