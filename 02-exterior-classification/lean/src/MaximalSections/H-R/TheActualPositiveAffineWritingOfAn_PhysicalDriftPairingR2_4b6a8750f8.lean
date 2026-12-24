import C30RTod5TheActualTwoDimensionalPositiveScreenPaysItsSmoothOriginalWeakEnergyFactorAndLiteralWeightedDriftPairing
import Mathlib.Analysis.Calculus.FDeriv.Comp

namespace EMClassification.Tod4
open Function Set
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

/-- The actual dual rows of a positive native screen after a true
constant affine angular rescaling. The original density supplies the
square factor separately; this is the unweighted physical pairing. -/
def c30rTod5OriginalAffineDualScreen (s a b c:ℝ):ℝ×ℝ×ℝ:=
  let d:=s^2*(a*c-b^2)
  (c/d,-b/d,a/d)

theorem c30rTod5_the_actual_rescaled_screen_inverse_is_positive_and_reads_the_same_two_native_tangent_contractions
    (s a b c:ℝ)(sp:0<s)
    (pos:∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair a b c v v) :
    let D:=c30rTod5OriginalAffineDualScreen s a b c
    (∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair D.1 D.2.1 D.2.2 v v) ∧
    (∀v w:Ω,c30rTod5ActualScreenDualPair D.1 D.2.1 D.2.2 (s • v) (s • w)=
       c30rTod5ActualScreenDualPair (c/(a*c-b^2)) (-b/(a*c-b^2)) (a/(a*c-b^2)) v w) := by
  intro D
  obtain ⟨ap,cp⟩:=c30rTod5_positive_actual_screen_quadratic_pays_both_native_positive_pivots a b c pos
  have D₀:0<a*c-b^2:=by
    have id:a*(c-b^2/a)=a*c-b^2:=by field_simp [ap.ne']
    exact id ▸ mul_pos ap cp
  let d:=s^2*(a*c-b^2)
  have dp:0<d:=mul_pos (sq_pos_of_pos sp) D₀
  constructor
  · intro v V
    let q:Ω:=(v.2,-v.1)
    have qn:q≠0:=by
      intro h
      apply V
      apply Prod.ext
      · have hv: -v.1=0:=congrArg Prod.snd h
        change v.1=0
        exact neg_eq_zero.mp hv
      · exact congrArg Prod.fst h
    have eq:c30rTod5ActualScreenDualPair D.1 D.2.1 D.2.2 v v=
        c30rTod5ActualScreenDualPair a b c q q/d:=by
      change c30rTod5ActualScreenDualPair (c/d) (-b/d) (a/d) v v=_
      dsimp [c30rTod5ActualScreenDualPair,q]
      field_simp [dp.ne'] <;> ring
    rw [eq]
    exact div_pos (pos q qn) dp
  · intro v w
    change c30rTod5ActualScreenDualPair (c/d) (-b/d) (a/d) (s • v) (s • w)=_
    change (c/d)*(s*v.1)*(s*w.1)+(-b/d)*((s*v.1)*(s*w.2)+(s*v.2)*(s*w.1))+
       (a/d)*(s*v.2)*(s*w.2)=_
    dsimp only [d,c30rTod5ActualScreenDualPair]
    field_simp [sp.ne',D₀.ne'] <;> ring

/-- Both genuine covectors rotate through the same constant affine
scale. In particular the original dual gradient plus scalar drift,
paired with the actual test derivative, has this unchanged value. -/
theorem c30rTod5_a_true_affine_angular_scale_transports_both_native_scalar_derivatives_and_their_one_physical_drift_pairing
    (s a b c:ℝ)(sp:0<s)
    (pos:∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair a b c v v)
    (o m x:Ω)(u v:Ω→ℝ)(h:Ω)
    (ud:DifferentiableAt ℝ u (o+s • (x-m)))
    (vd:DifferentiableAt ℝ v (o+s • (x-m))) :
    let A:=fun z:Ω=>o+s • (z-m)
    let D:=c30rTod5OriginalAffineDualScreen s a b c
    let d:=fun (f:Ω→ℝ) z=>(fderiv ℝ f z (1,0),fderiv ℝ f z (0,1))
    c30rTod5ActualScreenDualPair D.1 D.2.1 D.2.2
      (d (u∘A) x+u (A x) • (s • h)) (d (v∘A) x)=
    c30rTod5ActualScreenDualPair (c/(a*c-b^2)) (-b/(a*c-b^2)) (a/(a*c-b^2))
      (d u (A x)+u (A x) • h) (d v (A x)) := by
  intro A D d
  have atA:HasFDerivAt A (s • ContinuousLinearMap.id ℝ Ω) x:=by
    have H:HasFDerivAt (fun z:Ω=>z-m) (ContinuousLinearMap.id ℝ Ω) x:=
      (hasFDerivAt_id _).sub_const m
    exact (H.const_smul s).const_add o
  have delta(f:Ω→ℝ)(hf:DifferentiableAt ℝ f (A x)):d (f∘A) x=s • d f (A x):=by
    have deriv:HasFDerivAt (f∘A) ((fderiv ℝ f (A x)).comp (s • ContinuousLinearMap.id ℝ Ω)) x:=
      hf.hasFDerivAt.comp x atA
    apply Prod.ext <;>
      simp [d, deriv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
  change c30rTod5ActualScreenDualPair D.1 D.2.1 D.2.2
      (d (u∘A) x+u (A x) • (s • h)) (d (v∘A) x)=_
  rw [delta u ud,delta v vd]
  have pair:s • d u (A x)+u (A x) • (s • h)=s • (d u (A x)+u (A x) • h):=by
    rw [smul_add,smul_smul,smul_smul,mul_comm (u (A x))]
  rw [pair]
  exact (c30rTod5_the_actual_rescaled_screen_inverse_is_positive_and_reads_the_same_two_native_tangent_contractions
    s a b c sp pos).2 _ _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_rescaled_screen_inverse_is_positive_and_reads_the_same_two_native_tangent_contractions
#print axioms EMClassification.Tod4.c30rTod5_a_true_affine_angular_scale_transports_both_native_scalar_derivatives_and_their_one_physical_drift_pairing