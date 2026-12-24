import integration_tod3.SpinActualCompactPairedTailCancellation
import integration_tod3.PairedFluxActualDoubleSeamTest
import Mathlib.Analysis.Calculus.MeanValue

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem actual_spin_the_actual_Maxwell_folded_flux_vanishes_linearly_at_the_seam_in_either_order_without_differentiating_the_switch
    (u w t e z s A:ℝ) (sp:0≤s) (ap:1≤A) (u₀:0≤u) (w₀:0≤w)
    (vw:u+w≤A) (dif:|u-w|≤A*s) (time:|t|≤A*s) (electric:|e|≤A) (tangent:|z|≤A*s):
    |pairedNormalFlux u w t e z|≤(2*A^3+A^2)*s ∧ |pairedNormalFlux w u t e z|≤(2*A^3+A^2)*s:=by
  have a0:0≤A:=zero_le_one.trans ap
  have scal (v w:ℝ) (non:0≤v+w) (bound:v+w≤A) (d:|v-w|≤A*s):|pairedNormalFlux v w t e z|≤(2*A^3+A^2)*s:=by
    have az:A*s≤A^2*s:=mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg a0 (sub_nonneg.mpr ap)]) sp
    have mult:|t*(v+w)|≤A^2*s:=by
      rw [abs_mul,abs_of_nonneg non]
      exact (mul_le_mul time bound non (mul_nonneg a0 sp)).trans_eq (by ring)
    have sw:|max (v-w) (t*(v+w))|≤A^2*s:=by
      obtain ⟨l,r⟩:=abs_le.mp (d.trans az)
      exact abs_le.mpr ⟨l.trans (le_max_left _ _),max_le r (le_abs_self _ |>.trans mult)⟩
    unfold pairedNormalFlux
    calc _≤|2*max (v-w) (t*(v+w))*e|+|(v+w)*z|:=abs_sub _ _
         _≤2*(A^2*s)*A+A*(A*s):=by
            rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg non,abs_of_pos (by norm_num : (0:ℝ)<2)]
            exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left sw (by norm_num)) electric (abs_nonneg _) (by positivity)) (mul_le_mul bound tangent (abs_nonneg _) a0)
         _=_:=by ring
  exact ⟨scal u w (add_nonneg u₀ w₀) vw dif,scal w u (add_nonneg w₀ u₀) (by simpa only [add_comm w u] using vw) (by rw [abs_sub_comm];exact dif)⟩

theorem actual_spin_the_three_native_functions_with_zero_seam_trace_pay_the_genuine_switched_normal_on_the_one_sided_collar
    (u w t e z:ℝ→ℝ) (a S A:ℝ) (S0:0≤S) (aS:a∈Icc 0 S) (A1:1≤A)
    (trace:u 0=w 0 ∧ t 0=0 ∧ z 0=0)
    (jets:∀h∈({fun s=>u s-w s,t,z}:Set (ℝ→ℝ)),∀s∈Icc 0 S,DifferentiableAt ℝ h s ∧ |deriv h s|≤A)
    (bounded:0≤u a ∧ 0≤w a ∧ u a+w a≤A ∧ |e a|≤A):
    |pairedNormalFlux (u a) (w a) (t a) (e a) (z a)|≤(2*A^3+A^2)*a ∧
    |pairedNormalFlux (w a) (u a) (t a) (e a) (z a)|≤(2*A^3+A^2)*a:=by
  have grow (h:ℝ→ℝ) (he:h∈({fun s=>u s-w s,t,z}:Set (ℝ→ℝ))) (hz:h 0=0):|h a|≤A*a:=by
    have m:=(convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_deriv_le (fun s hs=>(jets h he s hs).1)
      (fun s hs=>by rw [Real.norm_eq_abs];exact (jets h he s hs).2) (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,S0⟩) aS
    simpa only [hz,sub_zero,Real.norm_eq_abs,abs_of_nonneg aS.1] using m
  exact actual_spin_the_actual_Maxwell_folded_flux_vanishes_linearly_at_the_seam_in_either_order_without_differentiating_the_switch _ _ _ _ _ _ _ aS.1 A1 bounded.1 bounded.2.1 bounded.2.2.1 (grow (fun s=>u s-w s) (by simp) (by simp [trace.1])) (grow t (by simp) trace.2.1) bounded.2.2.2 (grow z (by simp) trace.2.2)

#print axioms actual_spin_the_actual_Maxwell_folded_flux_vanishes_linearly_at_the_seam_in_either_order_without_differentiating_the_switch
#print axioms actual_spin_the_three_native_functions_with_zero_seam_trace_pay_the_genuine_switched_normal_on_the_one_sided_collar
end
end EMClassification.Tod3.SpinEnd
