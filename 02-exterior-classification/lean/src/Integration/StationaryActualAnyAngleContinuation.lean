import integration_tod3.StationaryActualAngleResidualJoin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-! The manuscript also runs the stationary transform backward
from an arbitrary regular angle. A cosine image of an open
angle interval contains a nonempty interval; this holds even
at a turning point, with no assumed sin sign. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set Polynomial
open scoped Topology Polynomial
noncomputable section

theorem actual_cos_nonconstant_on_open_interval (a ε : ℝ) (hε : 0<ε) :
    ∃ t∈Ioo (a-ε) (a+ε),Real.cos t≠Real.cos a := by
  let I := Ioo (a-ε) (a+ε)
  have hI : IsOpen I := isOpen_Ioo
  have ha : a∈I := ⟨by linarith,by linarith⟩
  by_contra H
  push Not at H
  have hsin (t : ℝ) (ht : t∈I) : Real.sin t=0 := by
    have ev : ∀ᶠ u in 𝓝 t,u∈I := hI.mem_nhds ht
    have e : Real.cos=ᶠ[𝓝 t] (fun _=>Real.cos a) := ev.mono H
    have hs := (Real.hasDerivAt_cos t).deriv
    rw [e.deriv_eq,deriv_const] at hs
    linarith only [hs]
  have he : ∀ᶠ t in 𝓝 a,t∈I := hI.mem_nhds ha
  have hs : Real.sin=ᶠ[𝓝 a] (fun _=>0) := he.mono hsin
  have hc := (Real.hasDerivAt_sin a).deriv
  rw [hs.deriv_eq,deriv_const] at hc
  have H0 := Real.sin_sq_add_cos_sq a
  rw [hsin a ha,←hc] at H0
  norm_num at H0

private theorem actual_continuous_polynomial_eval (p : ℝ[X]) : Continuous (fun s=>p.eval s) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun s : ℝ=>(p+q).eval s)=(fun s=>p.eval s)+(fun s=>q.eval s) := by
      funext s
      exact Polynomial.eval_add
    rw [h]
    exact hp.add hq
  | monomial n a =>
    have h : (fun s : ℝ=>(Polynomial.monomial n a).eval s)=
        (fun _ : ℝ=>a)*(id : ℝ→ℝ)^n := by
      funext s
      exact Polynomial.eval_monomial
    rw [h]
    exact (continuous_const : Continuous (fun _ : ℝ=>a)).mul (continuous_id.pow n)

theorem actual_rational_continuation_at_angle
    (D : ℝ[X]) (f : ℝ→ℝ) (a : ℝ)
    (hD : D.eval (Real.cos a)≠0) (hf : OverPolynomial D f)
    (zero : ∀ᶠ t in 𝓝 a,f (Real.cos t)=0) :
    ∀ s,D.eval s≠0→f s=0 := by
  have cont : Continuous (fun t=>D.eval (Real.cos t)) :=
    (actual_continuous_polynomial_eval D).comp Real.continuous_cos
  have good : ∀ᶠ t in 𝓝 a,D.eval (Real.cos t)≠0 :=
    cont.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hD)
  obtain ⟨ε,hε,hNear⟩ := Metric.eventually_nhds_iff.mp (good.and zero)
  let I := Ioo (a-ε) (a+ε)
  have ha : a∈I := ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,hct⟩ := actual_cos_nonconstant_on_open_interval a ε hε
  have C : (Real.cos '' I).OrdConnected :=
    ((convex_Ioo (a-ε) (a+ε)).isPreconnected.image Real.cos Real.continuous_cos.continuousOn).ordConnected
  have pa : Real.cos a∈Real.cos '' I := ⟨a,ha,rfl⟩
  have pt : Real.cos t∈Real.cos '' I := ⟨t,ht,rfl⟩
  have hOn (s : ℝ) (hs : s∈Real.cos '' I) : D.eval s≠0 ∧ f s=0 := by
    obtain ⟨u,hu,rfl⟩ := hs
    have hd : dist u a<ε := by
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact hNear hd
  rcases lt_or_gt_of_ne hct with h | h
  · refine polynomial_trace_continuation D f hf _ _ h ?_
    intro s hs
    exact hOn s (C.out pt pa ⟨hs.1.le,hs.2.le⟩)
  · refine polynomial_trace_continuation D f hf _ _ h ?_
    intro s hs
    exact hOn s (C.out pa pt ⟨hs.1.le,hs.2.le⟩)

theorem actual_rank_residual_zero_on_angle_interval
    (A B R : ℝ→R4) (V : ℝ→V4) (a ε : ℝ) (hε : 0<ε)
    (inv : ∀ t∈Ioo (a-ε) (a+ε),B t*A t=1)
    (hB : ∀ t∈Ioo (a-ε) (a+ε),MatrixAngleDeriv B (-(rankTerm StationaryRicci.stationTime (V t)*B t)) t)
    (hR : ∀ t∈Ioo (a-ε) (a+ε),MatrixAngleDeriv R (rankSymmetricReply (V t) (R t)) t)
    (h0 : R a=0) :
    ∀ t∈Ioo (a-ε) (a+ε),R t=0 := by
  let I := Ioo (a-ε) (a+ε)
  have hI : IsOpen I := isOpen_Ioo
  have ha : a∈I := ⟨by linarith,by linarith⟩
  have hConnected := (convex_Ioo (a-ε) (a+ε)).isPreconnected
  have hSym (t : ℝ) (ht : t∈I) (i j : Ix4) : R t i j=R t j i := by
    let f : ℝ→ℝ := fun t=>R t i j-R t j i
    have hf (t : ℝ) (ht : t∈I) : HasDerivAt f 0 t := by
      have hd := (hR t ht i j).sub (hR t ht j i)
      rwa [rankSymmetricReply_swap _ _ i j,sub_self] at hd
    have hEq := hI.is_const_of_deriv_eq_zero hConnected
      (fun t ht=>(hf t ht).differentiableAt.differentiableWithinAt)
      (fun t ht=>(hf t ht).deriv) ht ha
    change R t i j-R t j i=R a i j-R a j i at hEq
    rw [h0,Matrix.zero_apply,Matrix.zero_apply,sub_self] at hEq
    exact sub_eq_zero.mp hEq
  have hDer (t : ℝ) (ht : t∈I) : MatrixAngleDeriv (fun t=>(B t).transpose*R t*B t) 0 t := by
    let M := rankTerm StationaryRicci.stationTime (V t)
    have Hd : MatrixAngleDeriv R (M.transpose*R t+R t*M) t := by
      rw [actual_stationary_rank_covariant_reply (V t) (R t) (hSym t ht)]
      exact hR t ht
    exact actual_comoving_residual_derivative B R M (-(M*B t))
      (M.transpose*R t+R t*M) t (hB t ht) Hd rfl rfl
  intro t ht
  apply actual_residual_zero_from_inverse_transport (A t) (B t) (R t) (inv t ht)
  ext i j
  let f : ℝ→ℝ := fun t=>((B t).transpose*R t*B t) i j
  have hEq := hI.is_const_of_deriv_eq_zero hConnected
    (fun t ht=>(hDer t ht i j).differentiableAt.differentiableWithinAt)
    (fun t ht=>(hDer t ht i j).deriv) ht ha
  change f t=f a at hEq
  change f t=0
  rw [hEq]
  simp [f,h0]

theorem actual_transform_residual_from_any_regular_angle
    (A B R : ℝ→R4) (V : ℝ→V4) (a ε : ℝ) (hε : 0<ε)
    (inv : ∀ t∈Ioo (a-ε) (a+ε),B t*A t=1)
    (hB : ∀ t∈Ioo (a-ε) (a+ε),MatrixAngleDeriv B (-(rankTerm StationaryRicci.stationTime (V t)*B t)) t)
    (hR : ∀ t∈Ioo (a-ε) (a+ε),MatrixAngleDeriv R (rankSymmetricReply (V t) (R t)) t)
    (h0 : R a=0) (D : ℝ[X]) (hD : D.eval (Real.cos a)≠0)
    (Q : ℝ→R4) (rat : ∀ i j,OverPolynomial D (fun s=>Q s i j))
    (read : ∀ᶠ t in 𝓝 a,Q (Real.cos t)=R t) :
    ∀ s,D.eval s≠0→Q s=0 := by
  have hMem : ∀ᶠ t in 𝓝 a,t ∈ Ioo (a-ε) (a+ε) :=
    isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  have hz := hMem.mono (actual_rank_residual_zero_on_angle_interval A B R V a ε hε inv hB hR h0)
  intro s hs
  ext i j
  apply actual_rational_continuation_at_angle D (fun s=>Q s i j) a hD (rat i j) _ s hs
  filter_upwards [read,hz] with t ht hzt
  rw [ht,hzt,Matrix.zero_apply]

#print axioms actual_cos_nonconstant_on_open_interval
#print axioms actual_rational_continuation_at_angle
#print axioms actual_rank_residual_zero_on_angle_interval
#print axioms actual_transform_residual_from_any_regular_angle
end
end EMClassification.Tod3.StationaryTransform

