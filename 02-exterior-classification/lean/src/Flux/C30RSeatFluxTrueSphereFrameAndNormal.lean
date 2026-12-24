import _native_ldh_flux_15.C30RSeatFluxIntrinsicSphereDensity
import _native_ldh_flux_15.C30RSeatFluxUnsignedTriad

/-! Every actual direction of the original sphere supplies a pointwise
Euclidean frame, without an impossible global continuous tangent frame.
The physical unit conormal and its flux density do not depend on which
of these frames is used. In the original Gauss coordinates the conormal
is read by the exact old-to-harmonic metric transition. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 RestHarmonic SpinClifford PairedGeometry SpinEnd
open EMClassification.PairedFlux
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem every_true_unit_direction_supplies_a_native_spherical_frame_without_any_continuous_choice_of_its_two_angular_legs
    (ω:V3) (unit:dot3 ω ω=1) :
    ∃J:SpinRealMatrix,J.transpose*J=1 ∧ ∀i,J i 0=ω i := by
  let e:V3:=![1,0,0]
  by_cases h:ω=e
  · refine ⟨1,by simp,fun i=>?_⟩
    rw [h]
    fin_cases i <;> simp [e,Matrix.one_apply]
  let w:V3:=e-ω
  let q:ℝ:=dot3 w w
  have nq:w≠0:=by
    intro zero
    exact h (sub_eq_zero.mp zero).symm
  have qsum:q=w 0*w 0+w 1*w 1+w 2*w 2:=by simp [q,dot3,Fin.sum_univ_three]
  have qp:0<q:=by
    by_contra! nonpos
    apply nq
    have h0:w 0*w 0=0:=by
      nlinarith only [qsum,nonpos,sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]
    have h1:w 1*w 1=0:=by
      nlinarith only [qsum,nonpos,sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]
    have h2:w 2*w 2=0:=by
      nlinarith only [qsum,nonpos,sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]
    funext i
    fin_cases i
    · exact (mul_eq_zero.mp h0).elim id id
    · exact (mul_eq_zero.mp h1).elim id id
    · exact (mul_eq_zero.mp h2).elim id id
  have q₀:q=2*w 0:=by
    have w0:w 0=1-ω 0:=rfl
    have w1:w 1=0-ω 1:=rfl
    have w2:w 2=0-ω 2:=rfl
    have ωq:ω 0*ω 0+ω 1*ω 1+ω 2*ω 2=1:=by simpa [dot3,Fin.sum_univ_three] using unit
    rw [qsum,w0,w1,w2]
    nlinarith only [ωq]
  let a:ℝ:=2/q
  let J:SpinRealMatrix:=fun i j=>(1:SpinRealMatrix) i j-a*(w i*w j)
  have cancel:(-2)*a+a*a*q=0:=by
    dsimp only [a]
    field_simp [qp.ne'] <;> ring
  have norm:J.transpose*J=1:=by
    ext i j
    calc
      _=∑ k:Ix3,J k i*J k j:=by
        have formula:(J.transpose*J) i j=∑ k:Ix3,J.transpose i k*J k j:=
          Matrix.mul_apply
        simpa only [Matrix.transpose_apply] using formula
      _=(1:SpinRealMatrix) i j+((-2)*a+a*a*q)*(w i*w j):=by
        fin_cases i <;> fin_cases j <;>
          simp [J,Matrix.one_apply,Fin.sum_univ_three,q,dot3] <;> ring
      _=_:=by rw [cancel,zero_mul,add_zero]
  have hit:a*w 0=1:=by
    have wh:0<w 0:=by linarith only [qp,q₀]
    change 2/q*w 0=1
    rw [q₀]
    field_simp [wh.ne'] <;> ring
  refine ⟨J,norm,fun i=>?_⟩
  have identity:(1:SpinRealMatrix) i 0=e i:=by fin_cases i <;> simp [Matrix.one_apply,e]
  calc
    J i 0=e i-w i*(a*w 0):=by
      change (1:SpinRealMatrix) i 0-a*(w i*w 0)=_
      rw [identity]
      ring
    _=ω i:=by rw [hit,mul_one];change e i-(e i-ω i)=ω i;ring

theorem a_true_harmonic_spherical_conormal_transports_to_the_exact_old_Gauss_frame_with_unit_norm_and_the_same_outgoing_value
    (h g J:SpinRealMatrix) (hs:∀i j,h i j=h j i) (hp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic h v)
    (gs:∀i j,g i j=g j i) (gp:∀v:Tangent,v≠0→0<spinPhysicalQuadratic g v)
    (same:g=J.transpose*h*J) (ω:V3) (unit:dot3 ω ω=1) (r:ℝ):
    let U:=actualSpinCoframe h*J*actualSpinFrame g
    let n:=actualC30RNativeSphereOutwardUnitFrame g ω
    let old:=U *ᵥ n
    sq3 old=1 ∧ U.transpose *ᵥ old=n ∧
      ∃A:SpinRealMatrix,A.transpose*A=1 ∧ (∀i,A i 0=ω i) ∧
      ∀X:V3,r^2*restMassNativeSphereTangentGramArea g A*dot3 (U.transpose *ᵥ old) X=
        r^2*Real.sqrt g.det*dot3 (actualSpinFrame g *ᵥ X) ω := by
  intro U n old
  obtain ⟨A,orth,read⟩:=every_true_unit_direction_supplies_a_native_spherical_frame_without_any_continuous_choice_of_its_two_angular_legs ω unit
  have wn:ω≠0:=by
    intro h
    rw [h] at unit
    have bad:dot3 (0:V3) 0=0:=by simp [dot3]
    rw [bad] at unit
    exact zero_ne_one unit
  obtain ⟨un,flux⟩:=the_actual_spherical_conormal_in_the_same_physical_frame_is_unit_and_its_weighted_flux_is_independent_of_every_angular_leg_choice
    g A ω r gs gp wn orth (fun i=>(read i).symm)
  have o:U.transpose*U=1:=(each_actual_unsigned_metric_transition_gives_its_canonical_two_sided_isometric_triad h g J hs hp gs gp same).1
  have back:U.transpose *ᵥ old=n:=by unfold old;rw [Matrix.mulVec_mulVec,o,Matrix.one_mulVec]
  have square (v:V3):sq3 v=dot3 v v:=by simp [sq3,dot3,Fin.sum_univ_three] <;> ring
  have oldUnit:sq3 old=1:=by
    calc
      _=dot3 old old:=square _
      _=dot3 n (U.transpose *ᵥ old):=dot_on_transposed_legs U n old
      _=sq3 n:=by rw [back,square]
      _=1:=un
  refine ⟨oldUnit,back,A,orth,read,fun X=>?_⟩
  rw [back]
  exact flux X

#print axioms every_true_unit_direction_supplies_a_native_spherical_frame_without_any_continuous_choice_of_its_two_angular_legs
#print axioms a_true_harmonic_spherical_conormal_transports_to_the_exact_old_Gauss_frame_with_unit_norm_and_the_same_outgoing_value
end
end EMClassification.Tod3.C30RSeatFlux
