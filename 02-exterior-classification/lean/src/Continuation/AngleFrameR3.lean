import C30RLead14AnglePricesR2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Parseval with the actual Lorentz signs, proved by applying the
native invariance of trace to a rank-one endomorphism. It uses neither
an external observer coordinate system nor a bound on the curvatures. -/
theorem c30rLead14_rank_one_same_frame_signed_parseval
    (G : Cov2) (p : SpaceTimeModel) (e : Ix4→SpaceTimeModel)
    (ortho : ∀ i l,chartB G p (e i) (e l)=normDFrame i l)
    (S : ∀ a b,chartB G p a b=chartB G p b a) (V : SpaceTimeModel) :
    (∑ i : Ix4,normFrameSign i*(chartB G p (e i) V)^2)=chartB G p V V := by
  let g := chartB G p
  let A : SpaceTimeModel→L[ℝ]SpaceTimeModel := (g V).smulRight V
  have trace : normAxisTrace A.toLinearMap=g V V := by
    change (∑ i : Ix4,(A (eAxis i)) i)=g V V
    calc
      _ = ∑ i : Ix4,V i*g V (eAxis i) := by
        apply Finset.sum_congr rfl
        intro i _
        change g V (eAxis i)*V i=_
        ring
      _ = g V (∑ i : Ix4,V i • eAxis i) := by
        simp only [map_sum,map_smul,smul_eq_mul]
      _ = g V V := by rw [sum_smul_eAxis]
  have h := norm_frame_trace_reads_actual_connection G p e ortho A.toLinearMap
  rw [trace] at h
  calc
    _ = ∑ i : Ix4,normFrameSign i*g (e i) (A (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change normFrameSign i*(g (e i) V)^2=
        normFrameSign i*g (e i) ((g V (e i)) • V)
      rw [map_smul,smul_eq_mul,S V (e i)]
      ring
    _ = g V V := h.symm

theorem c30rLead14_actual_observer_tangent_components
    (G : Cov2) (p : SpaceTimeModel) (e : Ix4→SpaceTimeModel)
    (ortho : ∀ i l,chartB G p (e i) (e l)=normDFrame i l)
    (S : ∀ a b,chartB G p a b=chartB G p b a) (V : SpaceTimeModel)
    (unit : chartB G p V V= -1) (orient : 0< -chartB G p (e 0) V) :
    let v := -chartB G p (e 0) V
    1≤v ∧ (∑ i : Ix3,(chartB G p (e i.succ) V)^2)=v^2-1 ∧
      ∀ i : Ix3,|chartB G p (e i.succ) V|≤v := by
  let v := -chartB G p (e 0) V
  let W (i : Ix3) := chartB G p (e i.succ) V
  have E := c30rLead14_rank_one_same_frame_signed_parseval G p e ortho S V
  rw [unit,Fin.sum_univ_succ] at E
  simp only [normFrameSign,if_true,Fin.succ_ne_zero,ite_false,one_mul,neg_one_mul] at E
  change -(chartB G p (e 0) V)^2+(∑ i : Ix3,(W i)^2)= -1 at E
  have e₁ : (∑ i : Ix3,(W i)^2)=v^2-1 := by change _=(-chartB G p (e 0) V)^2-1; linarith only [E,neg_sq (chartB G p (e 0) V)]
  have e₂ : 0≤∑ i : Ix3,(W i)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  refine ⟨(sq_le_sq₀ zero_le_one orient.le).1 (by linarith only [e₁,e₂]),e₁,?_⟩
  intro i
  apply le_of_sq_le_sq _ orient.le
  rw [sq_abs]
  have K := Finset.single_le_sum (f:=fun i : Ix3=>(W i)^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  exact K.trans (e₁.le.trans (by linarith))

set_option maxHeartbeats 0 in
theorem c30rLead14_original_clock_direction_trace_is_its_physical_gradient
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (j : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (z : Ix3→SpaceModel) (G₀ : IsUnit (G (j x)).det)
    (ds : DifferentiableAt ℝ σ (j x)) (dj : DifferentiableAt ℝ j x)
    (q : 0<graphActualClockSquare G σ (j x))
    (e : Ix4→SpaceTimeModel) (he : ∀ i : Ix3,e i.succ=fderiv ℝ j x (z i))
    (O : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b)
    (S : ∀ a b,chartB G (j x) a b=chartB G (j x) b a)
    (future : 0< -chartB G (j x) (e 0) (graphActualTemporalObserver G σ (j x))) :
    let V := graphActualTemporalObserver G σ (j x)
    let v := -chartB G (j x) (e 0) V
    (∑ i : Ix3,(fderiv ℝ (σ∘j) x (z i))^2)=
      ((graphActualClockSquare G σ (j x))^((1/2):ℝ))^2*(v^2-1) := by
  let V := graphActualTemporalObserver G σ (j x)
  let v := -chartB G (j x) (e 0) V
  let a := (graphActualClockSquare G σ (j x))^((1/2):ℝ)
  let w (i : Ix3) := chartB G (j x) (e i.succ) V
  have W := (c30rLead14_actual_observer_tangent_components G (j x) e O S V
    (actualGraph_temporalObserver_unit G σ (j x) G₀ q) future).2.1
  have H (i : Ix3) : fderiv ℝ (σ∘j) x (z i)=-a*w i := by
    rw [c30rLead14_actual_clock_first_derivative_uses_its_own_observer G σ j x (z i) G₀ ds dj q,←he i]
  change (∑ i : Ix3,(fderiv ℝ (σ∘j) x (z i))^2)=a^2*(v^2-1)
  simp_rw [H,mul_pow,neg_sq,←Finset.mul_sum]
  rw [W]

set_option maxHeartbeats 0 in
/-- Exact log jet in each native straight direction, ready for both
the actual matrix inequality and the actual maximum test. -/
theorem c30rLead14_actual_log_native_direction_second
    (f : SpaceModel→ℝ) (x z : SpaceModel) (C : ContDiffAt ℝ 2 f x) (P : 0<f x)
    (nb : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y∧f y≠0) :
    fderiv ℝ (fun y=>Real.log (f y)) x z=fderiv ℝ f x z/f x ∧
    fderiv ℝ (fun y=>fderiv ℝ (fun w=>Real.log (f w)) y z) x z=
      fderiv ℝ (fun y=>fderiv ℝ f y z) x z/f x-(fderiv ℝ f x z/f x)^2 := by
  let g := fun y=>fderiv ℝ f y z
  have eq (y : SpaceModel) (D : DifferentiableAt ℝ f y) (Z : f y≠0) :
      fderiv ℝ (fun t=>Real.log (f t)) y z=g y/f y := by
    rw [(D.hasFDerivAt.log Z).fderiv]
    simp only [_root_.smul_apply,smul_eq_mul,div_eq_mul_inv,g]; ring
  have du : DifferentiableAt ℝ f x := C.differentiableAt (by decide)
  refine ⟨eq x du P.ne',?_⟩
  have N : (fun y=>fderiv ℝ (fun w=>Real.log (f w)) y z)=ᶠ[𝓝 x] (fun y=>g y/f y) :=
    nb.mono fun y h=>eq y h.1 h.2
  have gs : DifferentiableAt ℝ g x :=
    (((C.fderiv_right (m:=1) (by norm_num)).differentiableAt (by decide)).clm_apply (differentiableAt_const z))
  have I := (hasDerivAt_inv P.ne').comp_hasFDerivAt x du.hasFDerivAt
  have h := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L z) ((gs.hasFDerivAt.fun_mul I).fderiv)
  simp only [Function.comp_apply] at h
  rw [N.fderiv_eq]
  simp_rw [div_eq_mul_inv]
  rw [h]
  simp only [g,_root_.smul_apply,smul_eq_mul,_root_.add_apply]
  field_simp [P.ne']
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_rank_one_same_frame_signed_parseval
#print axioms EMClassification.Tod4.c30rLead14_actual_observer_tangent_components
#print axioms EMClassification.Tod4.c30rLead14_original_clock_direction_trace_is_its_physical_gradient
#print axioms EMClassification.Tod4.c30rLead14_actual_log_native_direction_second
