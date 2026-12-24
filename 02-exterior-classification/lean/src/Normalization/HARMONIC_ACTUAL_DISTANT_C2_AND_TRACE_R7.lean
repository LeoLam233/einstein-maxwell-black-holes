import TOD2_NORM_ANALYSIS_ACTUAL_C2_ON_SAME_FRECHET_AXES_R3
import TOD2_NORM_HARMONIC_ACTUAL_TAIL_FRECHET_AXES_R3

/-! Classical C² and zero Laplacian of one actual separated
anchored tail, using the full Fréchet derivative and the actual
Hessian's dominated continuity. No smoothness of the source is
assumed; only support separation and the given integrable prices. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestNewton
open scoped ENNReal Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def normActualDistantHessian (R:ℝ) (f:SpaceModel→ℝ) (i j:Ix3) (x:SpaceModel) : ℝ :=
  ∫ y,({z:SpaceModel|R<‖z‖}:Set SpaceModel).indicator (fun z=>graphNewtonHessian (x-z) i j*f z) y

theorem norm_actual_Hessian_kernel_continuousAt_off_pole (x:SpaceModel)
    (X:x≠0) (i j:Ix3) : ContinuousAt (fun z=>graphNewtonHessian z i j) x := by
  unfold graphNewtonHessian
  let P (k:Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
  have D (k:Ix3) : ContinuousAt (fun z:SpaceModel=>z k) x := (P k).continuous.continuousAt
  have A (p:ℝ) : ContinuousAt (fun z=>((graphNewtonQ z)^p:ℝ)) x :=
    ((actualGraphNewtonQ_rpow x (endUnitAxis 0) p X).differentiableAt).continuousAt
  exact continuousAt_const.mul (((A _).mul continuousAt_const).sub
    (((continuousAt_const.mul (A _)).mul (D i)).mul (D j)))

set_option maxHeartbeats 900000 in
theorem norm_actual_harmonic_distant_C2_zero_trace
    (f:SpaceModel→ℝ) (R δ C:ℝ) (Rp:0<R) (D0:0<δ) (C0:0≤C)
    (Fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ)) :
    let O : Set SpaceModel := {x|‖x‖<R/4}
    let K := normActualHarmonicAnchoredDistant R f
    ContDiffOn ℝ 2 K O ∧ ∀x∈O,graphNewtonScalarLaplace K x=0 := by
  let O : Set SpaceModel := {x|‖x‖<R/4}
  let S : Set SpaceModel := {y|R<‖y‖}
  let K := normActualHarmonicAnchoredDistant R f
  let J (i j:Ix3) (x y:SpaceModel) := S.indicator (fun z=>graphNewtonHessian (x-z) i j*f z) y
  let B := fun y:SpaceModel=>(32*graphNewtonScale*C)*actualRestRadialTail R (-4-δ) ‖y‖
  have o : IsOpen O := isOpen_lt continuous_norm continuous_const
  have Sm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have xR (x:SpaceModel) (hx:x∈O) : 2*‖x‖≤R := by
    have A : ‖x‖<R/4 := hx
    linarith only [A,Rp]
  have BI : Integrable B volume := (actual_rest_true_radial_power_tail_integrable R (-4-δ) Rp
    (by linarith)).1.const_mul _
  have JC (i j:Ix3) : ContinuousOn (normActualDistantHessian R f i j) O := by
    apply continuousOn_of_dominated (F:=J i j) (bound:=B)
    · intro x _
      exact (((norm_actual_newton_hessian_measurable i j).comp
        (measurable_const.sub measurable_id)).mul Fm).indicator Sm |>.aestronglyMeasurable
    · intro x hx
      apply Eventually.of_forall
      intro y
      by_cases Y:y∈S
      · have y0 : 0<‖y‖ := Rp.trans Y
        rw [show J i j x y=graphNewtonHessian (x-y) i j*f y from indicator_of_mem Y _,
          show B y=(32*graphNewtonScale*C)*‖y‖^(-4-δ) from congrArg
            (fun v:ℝ=>(32*graphNewtonScale*C)*v) (indicator_of_mem (show ‖y‖∈Ioi R from Y) _),
          Real.norm_eq_abs,abs_mul]
        calc
          _ ≤ (32*graphNewtonScale*‖y‖^(-3:ℝ))*(C*‖y‖^(-1-δ)) :=
            mul_le_mul (norm_actual_harmonic_hessian_kernel_far_point _ y i j y0 ((xR x hx).trans Y.le))
              (H y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
          _ = _ := by rw [←show (-3:ℝ)+(-1-δ)= -4-δ by ring,Real.rpow_add y0];ring
      · simp only [J,B,actualRestRadialTail,indicator_of_notMem Y,
          indicator_of_notMem (show ‖y‖∉Ioi R from Y),norm_zero,mul_zero,le_refl]
    · exact BI
    · apply Eventually.of_forall
      intro y
      by_cases Y:y∈S
      · intro x hx
        have Z : x-y≠0 := by
          intro D
          have T := xR x hx
          rw [sub_eq_zero.mp D] at T
          have U : R<‖y‖ := Y
          linarith only [U,T,Rp]
        have V : ContinuousAt (fun z:SpaceModel=>z-y) x := continuousAt_id.sub continuousAt_const
        have K : ContinuousAt (fun v:SpaceModel=>graphNewtonHessian v i j)
            ((fun z:SpaceModel=>z-y) x) := norm_actual_Hessian_kernel_continuousAt_off_pole _ Z i j
        have L : ContinuousAt ((fun v:SpaceModel=>graphNewtonHessian v i j) ∘ (fun z:SpaceModel=>z-y)) x :=
          K.comp (f:=fun z:SpaceModel=>z-y) (x:=x) V
        have E : ContinuousAt (fun z:SpaceModel=>graphNewtonHessian (z-y) i j*f y) x :=
          L.mul continuousAt_const
        simpa only [J,indicator_of_mem Y] using E.continuousWithinAt
      · simp only [J,indicator_of_notMem Y,continuousOn_const]
  have D (x:SpaceModel) (hx:x∈O) := norm_actual_harmonic_distant_true_Frechet_axes f R δ C Rp D0 C0 Fm H x
    (show ‖x‖<R/2 by have t:‖x‖<R/4:=hx;linarith only [t,Rp])
  have A (i:Ix3) (x:SpaceModel) (hx:x∈O) :
      normActualScalarAxisDir i K x=normActualDistantGradient R f i x :=
    (norm_actual_harmonic_far_integral_first_axis_derivative f x i R δ C Rp
      (show ‖x‖≤R/4 from (show ‖x‖<R/4 from hx).le) D0 C0 Fm H).deriv
  have E (i j:Ix3) (x:SpaceModel) (hx:x∈O) :
      normActualScalarAxisDir j (normActualDistantGradient R f i) x=normActualDistantHessian R f i j x :=
    (norm_actual_harmonic_far_integral_second_axis_derivative f x i j R δ C Rp
      (show ‖x‖≤R/4 from (show ‖x‖<R/4 from hx).le) D0 C0 Fm H).deriv
  have KC := norm_actual_C2On_from_own_axis_and_frechet_derivatives O o K (fun x hx=>(D x hx).1)
    (normActualDistantGradient R f) A (fun i x hx=>(D x hx).2 i) (normActualDistantHessian R f) E JC
  change ContDiffOn ℝ 2 K O ∧ ∀x∈O,graphNewtonScalarLaplace K x=0
  refine ⟨KC,?_⟩
  intro x hx
  have read (i:Ix3) (z:SpaceModel) (hz:z∈O) :
      normActualScalarAxisDir i K z=graphDir (endUnitAxis i) K z :=
    norm_actual_scalar_axis_reads_same_fderiv K z i (D z hz).1
  have d1 (i:Ix3) : DifferentiableAt ℝ (graphDir (endUnitAxis i) K) x := by
    have EQ : graphDir (endUnitAxis i) K=ᶠ[𝓝 x] normActualDistantGradient R f i :=
      (show ∀ᶠz in 𝓝 x,z∈O from o.mem_nhds hx).mono (fun z hz=>(read i z hz).symm.trans (A i z hz))
    exact ((D x hx).2 i).congr_of_eventuallyEq EQ
  unfold graphNewtonScalarLaplace
  calc
    _=∑i:Ix3,normActualScalarAxisDir i (normActualScalarAxisDir i K) x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_actual_scalar_axis_derivative_congr_on_ball _ _ x i
        ((show ∀ᶠz in 𝓝 x,z∈O from o.mem_nhds hx).mono (fun z hz=>read i z hz)),norm_actual_scalar_axis_reads_same_fderiv _ _ _ (d1 i)]
    _=0 := norm_actual_harmonic_far_laplacian_zero f x R δ C Rp hx D0 C0 Fm H

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_distant_C2_zero_trace
