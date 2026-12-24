import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The true signed KN collar time shift has derivative A/Δ
in both the simple and double-root cases. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

def originalKNExteriorClockCorrection (P:Parameters) (r:ℝ) : ℝ :=
  let a := outer P
  let b := innerRoot P
  if a=b then r+2*a*Real.log (r-a)-radialA P a/(r-a)
  else r+(radialA P a/(a-b))*Real.log (r-a)-(radialA P b/(a-b))*Real.log (r-b)

theorem kn_actual_outer_ge_inner (P:Parameters) : innerRoot P≤outer P := by
  unfold innerRoot outer
  have q : 0≤gap P := Real.sqrt_nonneg _
  linarith only [q]

theorem kn_actual_clock_correction_has_original_derivative
    (P:Parameters) (r:ℝ) (hr:outer P<r) :
    HasDerivAt (originalKNExteriorClockCorrection P) (radialA P r/radialDelta P r) r := by
  let a := outer P
  let b := innerRoot P
  have ab : b≤a := kn_actual_outer_ge_inner P
  have A0 : 0<r-a := sub_pos.mpr hr
  have B0 : 0<r-b := sub_pos.mpr (ab.trans_lt hr)
  have d (c:ℝ) : HasDerivAt (fun y:ℝ=>y-c) 1 r := by
    simpa only [id,sub_zero] using ((hasDerivAt_id r).sub_const c)
  have l (c:ℝ) (hc:r-c≠0) : HasDerivAt (fun y:ℝ=>Real.log (y-c)) (r-c)⁻¹ r := by
    have q := (Real.hasDerivAt_log hc).comp r (d c)
    simpa only [Function.comp_def,mul_one,one_div] using q
  have E : radialDelta P r=(r-a)*(r-b) := (kn_original_root_exact_and_nonnegative P r).1
  by_cases e:a=b
  · have eq : originalKNExteriorClockCorrection P=(fun y=>y+2*a*Real.log (y-a)-radialA P a/(y-a)) := by
      unfold originalKNExteriorClockCorrection
      funext y
      rw [ite_eq_left e]
    have dA := ((hasDerivAt_id r).add ((l a A0.ne').const_mul (2*a))).sub
      ((hasDerivAt_const r (radialA P a)).div (d a) A0.ne')
    rw [eq]
    apply dA.congr_deriv
    change 1+2*a*(r-a)⁻¹-(0*(r-a)-radialA P a*1)/(r-a)^2=_
    rw [E,←e]
    field_simp [A0.ne']
    unfold radialA
    ring
  · have eq : originalKNExteriorClockCorrection P=(fun y=>y+
      (radialA P a/(a-b))*Real.log (y-a)-(radialA P b/(a-b))*Real.log (y-b)) := by
      unfold originalKNExteriorClockCorrection
      funext y
      rw [ite_eq_right e]
    have dA := ((hasDerivAt_id r).add ((l a A0.ne').const_mul (radialA P a/(a-b)))).sub
      ((l b B0.ne').const_mul (radialA P b/(a-b)))
    rw [eq]
    apply dA.congr_deriv
    change 1+radialA P a/(a-b)*(r-a)⁻¹-radialA P b/(a-b)*(r-b)⁻¹=_
    rw [E]
    field_simp [A0.ne',B0.ne',sub_ne_zero.mpr e]
    unfold radialA
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_outer_ge_inner
#print axioms EMClassification.KNConverse.kn_actual_clock_correction_has_original_derivative
