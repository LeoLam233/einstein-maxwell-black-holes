import CLASSIFICATION_TARGET_G_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The original published MP root observables all have the same
nonzero incoming radial pairing and zero generator-norm derivative. -/
namespace EMClassification.MPCenters
open Set Function Filter
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
variable {k:ℕ}

theorem mp_actual_published_every_same_original_label_has_zero_surface_gravity
    (P:MPCenters k) : P.GeometricEndDegeneracy := by
  intro i n _N
  let m:=P.mass i
  have mpos:0<m:=P.mass_pos i
  have H0 : P.collarScaledH i 0 n=m:=by simp [collarScaledH,m]
  refine ⟨by simp [ingoingGeneratorNorm],?_,?_⟩
  · unfold ingoingGeneratorRadial
    rw [H0]
    change 0<((m+0*P.collarRegularPart i 0 n)/m)^2
    simp [mpos.ne']
  · let Y:=fun (j:Fin k) (r:ℝ) (a:Fin 3)=>P.center i a+r*n a-P.center j a
    have S (j:Fin k) : ContDiff ℝ 1 (fun r=>spatialDot (Y j r) (Y j r)):=by
      unfold spatialDot
      apply ContDiff.sum
      intro a _
      unfold Y
      fun_prop
    have hS (j:Fin k) (J:j≠i) : 0<spatialDot (Y j 0) (Y j 0):=by
      have N : Y j 0≠0:=by
        intro Z
        apply Ne.symm J
        apply P.distinct
        funext a
        have T:=congrFun Z a
        change P.center i a+0*n a-P.center j a=0 at T
        linarith only [T]
      have T : ∃a:Fin 3,Y j 0 a≠0:=by
        by_contra! K
        exact N (funext K)
      obtain ⟨a,A⟩:=T
      unfold spatialDot
      exact (mul_self_pos.mpr A).trans_le
        (Finset.single_le_sum (f:=fun v:Fin 3=>Y j 0 v*Y j 0 v) (fun _ _=>mul_self_nonneg _) (Finset.mem_univ a))
    have C (j:Fin k) : ContDiffAt ℝ 1
        (fun r:ℝ=>if j=i then (0:ℝ) else P.mass j/Real.sqrt (spatialDot (Y j r) (Y j r))) 0:=by
      by_cases K:j=i
      · simp [K,contDiffAt_const]
      · simp only [ite_eq_right K]
        exact contDiffAt_const.div ((S j).contDiffAt.sqrt (hS j K).ne')
          (Real.sqrt_pos.2 (hS j K)).ne'
    have L : ContDiffAt ℝ 1 (fun r=>P.collarRegularPart i r n) 0:=by
      unfold collarRegularPart
      exact contDiffAt_const.add (ContDiffAt.sum (fun j _=>C j))
    have H : DifferentiableAt ℝ (fun r=>P.collarScaledH i r n) 0:=
      (contDiffAt_const.add (contDiffAt_id.mul L)).differentiableAt (by simp)
    have mp : P.collarScaledH i 0 n≠0:=H0.symm ▸ mpos.ne'
    have d := ((hasDerivAt_id (0:ℝ)).div H.hasDerivAt mp).pow 2 |>.neg
    change deriv (-(id / fun r:ℝ=>P.collarScaledH i r n)^2) 0=0
    rw [d.deriv]
    norm_num [Pi.div_apply]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_published_every_same_original_label_has_zero_surface_gravity
