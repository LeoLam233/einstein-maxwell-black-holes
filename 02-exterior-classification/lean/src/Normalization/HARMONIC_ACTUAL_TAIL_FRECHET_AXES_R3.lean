import TOD2_NORM_ANALYSIS_ACTUAL_PARAMETER_INTEGRAL_AXES
import TOD2_NORM_HARMONIC_ANCHORED_FAR_TAIL_EXACT_LAPLACIAN_R9
import TOD2_NORM_HARMONIC_ACTUAL_NEWTON_KERNEL_MEASURABILITY_R2

/-! The old scalar-axis DCT receipts for the tail are upgraded
to actual Fréchet derivatives, without assuming the already
desired differentiability. Both integrals still use the same
non-L¹ source and the original Euclidean measure. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestNewton
open scoped ENNReal Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def normActualDistantGradient (R:ℝ) (f:SpaceModel→ℝ) (i:Ix3) (x:SpaceModel) : ℝ :=
  ∫ y,({z:SpaceModel|R<‖z‖}:Set SpaceModel).indicator (fun z=>graphNewtonGradient (x-z) i*f z) y

set_option maxHeartbeats 1000000 in
theorem norm_actual_harmonic_distant_true_Frechet_axes
    (f:SpaceModel→ℝ) (R δ C:ℝ) (Rp:0<R) (D0:0<δ) (C0:0≤C)
    (Fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ))
    (x:SpaceModel) (X:‖x‖<R/2) :
    DifferentiableAt ℝ (normActualHarmonicAnchoredDistant R f) x ∧
      ∀ i:Ix3,DifferentiableAt ℝ (normActualDistantGradient R f i) x := by
  let O : Set SpaceModel := {x|‖x‖<R/2}
  let S : Set SpaceModel := {y|R<‖y‖}
  have Op : IsOpen O := isOpen_lt continuous_norm continuous_const
  have Sm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have xr (z:SpaceModel) (hz:z∈O) : 2*‖z‖≤R := by
    have h : ‖z‖<R/2 := hz
    linarith only [h]
  have nz (z y:SpaceModel) (hz:z∈O) (hy:y∈S) : z-y≠0 := by
    intro E
    have Q := xr z hz
    rw [sub_eq_zero.mp E] at Q
    have b : R<‖y‖ := hy
    linarith only [Q,b,Rp]
  let K (x y:SpaceModel) := S.indicator (fun z=>normActualHarmonicAnchoredKernel x z*f z) y
  let G (x y:SpaceModel) (i:Ix3) :=
    S.indicator (fun z=>graphNewtonGradient (x-z) i*f z) y
  let J (i:Ix3) (x y:SpaceModel) (j:Ix3) :=
    S.indicator (fun z=>graphNewtonHessian (x-z) i j*f z) y
  let B1 := fun y:SpaceModel=>(4*graphNewtonScale*C)*actualRestRadialTail R (-3-δ) ‖y‖
  let B2 := fun y:SpaceModel=>(32*graphNewtonScale*C)*actualRestRadialTail R (-4-δ) ‖y‖
  have Nm : Measurable graphNewtonPotential := by
    rw [show graphNewtonPotential=(fun z:SpaceModel=>-graphNewtonScale*‖z‖⁻¹) from
      funext actualNewton_potential_length]
    exact measurable_const.mul measurable_norm.inv
  have Km (z:SpaceModel) : Measurable (K z) :=
    (((Nm.comp (measurable_const.sub measurable_id)).sub (Nm.comp measurable_id.neg)).mul Fm).indicator Sm
  have Gm (z:SpaceModel) (i:Ix3) : Measurable (fun y=>G z y i) :=
    (((norm_actual_newton_gradient_measurable i).comp (measurable_const.sub measurable_id)).mul Fm).indicator Sm
  have Jm (z:SpaceModel) (i j:Ix3) : Measurable (fun y=>J i z y j) :=
    (((norm_actual_newton_hessian_measurable i j).comp (measurable_const.sub measurable_id)).mul Fm).indicator Sm
  have IK (z:SpaceModel) (hz:z∈O) : Integrable (K z) volume :=
    (norm_actual_harmonic_anchored_source_far_tail f z R δ C Rp (xr z hz) D0 C0 Fm H).1
  have IG (i:Ix3) (z:SpaceModel) (hz:z∈O) : Integrable (fun y=>G z y i) volume :=
    (norm_actual_gradient_source_far_tail f z i R δ C Rp (xr z hz) D0 C0 Fm H).1
  have B1i : Integrable B1 volume := (actual_rest_true_radial_power_tail_integrable R (-3-δ) Rp
    (by linarith)).1.const_mul _
  have B2i : Integrable B2 volume := (actual_rest_true_radial_power_tail_integrable R (-4-δ) Rp
    (by linarith)).1.const_mul _
  have BG (y z:SpaceModel) (hz:z∈O) (i:Ix3) : |G z y i|≤B1 y := by
    by_cases Y:y∈S
    · have y0 : 0<‖y‖ := Rp.trans Y
      rw [show G z y i=graphNewtonGradient (z-y) i*f y from indicator_of_mem Y _,
        show B1 y=(4*graphNewtonScale*C)*‖y‖^(-3-δ) from congrArg
          (fun v:ℝ=>(4*graphNewtonScale*C)*v) (indicator_of_mem (show ‖y‖∈Ioi R from Y) _),abs_mul]
      calc
        _≤(4*graphNewtonScale*‖y‖^(-2:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (norm_actual_gradient_kernel_far_point _ y i y0 ((xr z hz).trans Y.le))
            (H y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
        _=_ := by rw [←show (-2:ℝ)+(-1-δ)= -3-δ by ring,Real.rpow_add y0];ring
    · simp only [G,B1,actualRestRadialTail,indicator_of_notMem Y,
        indicator_of_notMem (show ‖y‖∉Ioi R from Y),abs_zero,mul_zero,le_refl]
  have BJ (i:Ix3) (y z:SpaceModel) (hz:z∈O) (j:Ix3) : |J i z y j|≤B2 y := by
    by_cases Y:y∈S
    · have y0 : 0<‖y‖ := Rp.trans Y
      rw [show J i z y j=graphNewtonHessian (z-y) i j*f y from indicator_of_mem Y _,
        show B2 y=(32*graphNewtonScale*C)*‖y‖^(-4-δ) from congrArg
          (fun v:ℝ=>(32*graphNewtonScale*C)*v) (indicator_of_mem (show ‖y‖∈Ioi R from Y) _),abs_mul]
      calc
        _≤(32*graphNewtonScale*‖y‖^(-3:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (norm_actual_harmonic_hessian_kernel_far_point _ y i j y0 ((xr z hz).trans Y.le))
            (H y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
        _=_ := by rw [←show (-3:ℝ)+(-1-δ)= -4-δ by ring,Real.rpow_add y0];ring
    · simp only [J,B2,actualRestRadialTail,indicator_of_notMem Y,
        indicator_of_notMem (show ‖y‖∉Ioi R from Y),abs_zero,mul_zero,le_refl]
  have DK (y z:SpaceModel) (hz:z∈O) : ∃L:SpaceModel→L[ℝ]ℝ,
      HasFDerivAt (fun t=>K t y) L z ∧ ∀i,L (endUnitAxis i)=G z y i := by
    by_cases Y:y∈S
    · have Z := nz z y hz Y
      have F : DifferentiableAt ℝ graphNewtonPotential (z-y) := by
        unfold graphNewtonPotential
        exact ((actualGraphNewtonQ_rpow (z-y) (endUnitAxis 0) (-(1/2):ℝ) Z).const_mul _).differentiableAt
      let L := f y • fderiv ℝ graphNewtonPotential (z-y)
      refine ⟨L,?_,?_⟩
      · have P := (((F.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).sub_const
          (graphNewtonPotential (-y))).mul_const (f y))
        simpa only [K,L,indicator_of_mem Y,normActualHarmonicAnchoredKernel,Function.comp_apply,id_eq,
          ContinuousLinearMap.comp_id] using P
      · intro i
        simp only [G,L,indicator_of_mem Y,smul_apply,smul_eq_mul]
        rw [actualGraphNewtonPotential_first _ i Z,mul_comm]
    · exact ⟨0,by simpa only [K,indicator_of_notMem Y] using (hasFDerivAt_const (c:=0) z),
        fun i=>by simp only [G,indicator_of_notMem Y,zero_apply]⟩
  have DG (i:Ix3) (y z:SpaceModel) (hz:z∈O) : ∃L:SpaceModel→L[ℝ]ℝ,
      HasFDerivAt (fun t=>G t y i) L z ∧ ∀j,L (endUnitAxis j)=J i z y j := by
    by_cases Y:y∈S
    · have Z := nz z y hz Y
      let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
      have F : DifferentiableAt ℝ (fun z=>graphNewtonGradient z i) (z-y) :=
        (((actualGraphNewtonQ_rpow (z-y) (endUnitAxis 0) (-(3/2):ℝ) Z).const_mul
          graphNewtonScale).mul P.hasFDerivAt).differentiableAt
      let L := f y • fderiv ℝ (fun t=>graphNewtonGradient t i) (z-y)
      refine ⟨L,?_,?_⟩
      · have Q := (F.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).mul_const (f y)
        simpa only [G,L,indicator_of_mem Y,Function.comp_apply,id_eq,ContinuousLinearMap.comp_id] using Q
      · intro j
        simp only [J,L,indicator_of_mem Y,smul_apply,smul_eq_mul]
        rw [actualGraphNewtonGradient_second _ i j Z,mul_comm]
    · exact ⟨0,by simpa only [G,indicator_of_notMem Y] using (hasFDerivAt_const (c:=0) z),
        fun j=>by simp only [J,indicator_of_notMem Y,zero_apply]⟩
  exact ⟨(norm_actual_parametric_integral_from_domination_of_true_axes volume O Op K G B1
      Km Gm IK B1i BG DK x X).differentiableAt,
    fun i=>(norm_actual_parametric_integral_from_domination_of_true_axes volume O Op
      (fun z y=>G z y i) (J i) B2 (fun z=>Gm z i) (fun z=>Jm z i)
      (IG i) B2i (BJ i) (DG i) x X).differentiableAt⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_distant_true_Frechet_axes
