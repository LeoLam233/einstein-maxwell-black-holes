import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_GRADIENT_FAR_R8
import Mathlib.Analysis.Calculus.ParametricIntegral
import integration_tod3.RestNewtonActualHarmonicFarRays

/-! The noncompact portion of the actual anchored Newton function
really is differentiable on the smaller position ball. This is
a derivative of the same integral, not a substitute gradient. -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open Tod4 Tod3.RestNewton
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_far_integral_first_axis_derivative
    (f:SpaceModel→ℝ) (x:SpaceModel) (i:Ix3) (R δ C:ℝ)
    (Rp:0<R) (RX:‖x‖≤R/4) (D0:0<δ) (C0:0≤C)
    (Fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ)) :
    let S : Set SpaceModel := {y|R<‖y‖}
    HasDerivAt
      (fun t:ℝ=>∫ y,(S.indicator (fun z=>normActualHarmonicAnchoredKernel (x+t • endUnitAxis i) z*f z)) y)
      (∫ y,(S.indicator (fun z=>graphNewtonGradient (x-z) i*f z)) y) 0 := by
  let S : Set SpaceModel := {y|R<‖y‖}
  let a := endUnitAxis i
  let X := fun t:ℝ=>x+t • a
  let V := fun (t:ℝ)=> S.indicator (fun y=>normActualHarmonicAnchoredKernel (X t) y*f y)
  let W := fun (t:ℝ)=> S.indicator (fun y=>graphNewtonGradient (X t-y) i*f y)
  let B := fun y:SpaceModel=>(4*graphNewtonScale*C)*actualRestRadialTail R (-3-δ) ‖y‖
  let T := Ioo (-(R/4)) (R/4)
  have Ta : T∈𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have Sa : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have a1 : ‖a‖=1 := by
    simpa only [a,one_smul] using (actual_rest_axis_length_and_slot 1 zero_le_one i i).1
  have Xb (t:ℝ) (ht:t∈T) : 2*‖X t‖≤R := by
    have L := norm_add_le x (t • a)
    rw [norm_smul,Real.norm_eq_abs,a1,mul_one] at L
    have Ht : |t|≤R/4 := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    exact (mul_le_mul_of_nonneg_left L (by norm_num)).trans (by linarith only [RX,Ht])
  have Nm : Measurable graphNewtonPotential := by
    have E : graphNewtonPotential=(fun z:SpaceModel=>-graphNewtonScale*‖z‖⁻¹) :=
      funext actualNewton_potential_length
    rw [E]
    exact measurable_const.mul measurable_norm.inv
  have Gm : Measurable (fun z:SpaceModel=>graphNewtonGradient z i) := by
    simp_rw [actual_rest_Newton_gradient_exact_norm_slots]
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have c : Measurable (fun z:SpaceModel=>z i) := L.continuous.measurable
    have E : (fun z:SpaceModel=>‖z‖^(-3:ℝ))=(fun z:SpaceModel=>(‖z‖^3)⁻¹) := by
      funext z
      rw [show (-3:ℝ)= -(3:ℝ) by norm_num,Real.rpow_neg (norm_nonneg _)]
      exact congrArg (fun z:ℝ=>z⁻¹) (Real.rpow_natCast ‖z‖ 3)
    have r : Measurable (fun z:SpaceModel=>‖z‖^(-3:ℝ)) := by
      rw [E]
      exact (measurable_norm.pow_const _).inv
    exact (measurable_const.mul r).mul c
  have VM (t:ℝ) : Measurable (V t) :=
    (((Nm.comp (measurable_const.sub measurable_id)).sub
      (Nm.comp measurable_id.neg)).mul Fm).indicator Sa
  have WM (t:ℝ) : Measurable (W t) :=
    ((Gm.comp (measurable_const.sub measurable_id)).mul Fm).indicator Sa
  have V0 : Integrable (V 0) volume := (norm_actual_harmonic_anchored_source_far_tail f (X 0) R δ C Rp
    (by dsimp [X];rw [zero_smul,add_zero];linarith only [RX,Rp]) D0 C0 Fm H).1
  have BI : Integrable B volume := (actual_rest_true_radial_power_tail_integrable R (-3-δ) Rp (by linarith)).1.const_mul _
  have Dom (y:SpaceModel) (t:ℝ) (ht:t∈T) : ‖W t y‖≤B y := by
    by_cases Y:y∈S
    · have y0 : 0<‖y‖ := Rp.trans Y
      rw [show W t y=graphNewtonGradient (X t-y) i*f y from indicator_of_mem Y _,
        show B y=(4*graphNewtonScale*C)*‖y‖^(-3-δ) from congrArg
          (fun v:ℝ=>(4*graphNewtonScale*C)*v) (indicator_of_mem (show ‖y‖∈Ioi R from Y) _),
        Real.norm_eq_abs,abs_mul]
      calc
        _≤(4*graphNewtonScale*‖y‖^(-2:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (norm_actual_gradient_kernel_far_point _ y i y0 ((Xb t ht).trans Y.le))
            (H y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
        _=_ := by
          rw [←show (-2:ℝ)+(-1-δ)= -3-δ by ring,Real.rpow_add y0]
          ring
    · rw [show W t y=0 from indicator_of_notMem Y _,
        show B y=0 from by dsimp [B,actualRestRadialTail]; rw [indicator_of_notMem (show ‖y‖∉Ioi R from Y),mul_zero],norm_zero]
  have DX (t:ℝ) : HasDerivAt X a t := by
    simpa [X] using (((hasDerivAt_id' t).smul_const a).const_add x)
  have DD (y:SpaceModel) (t:ℝ) (ht:t∈T) : HasDerivAt (fun u=>V u y) (W t y) t := by
    by_cases Y:y∈S
    · have Z : X t-y≠0 := by
        intro K
        have Eq := sub_eq_zero.mp K
        have Q := Xb t ht
        rw [Eq] at Q
        change R<‖y‖ at Y
        linarith
      have G : DifferentiableAt ℝ graphNewtonPotential (X t-y) := by
        unfold graphNewtonPotential
        exact ((actualGraphNewtonQ_rpow (X t-y) a (-(1/2):ℝ) Z).const_mul _).differentiableAt
      have P := G.hasFDerivAt.comp_hasDerivAt t ((DX t).sub_const y)
      have J : fderiv ℝ graphNewtonPotential (X t-y) a=graphNewtonGradient (X t-y) i :=
        actualGraphNewtonPotential_first _ i Z
      rw [J] at P
      have Q := ((P.sub_const (graphNewtonPotential (-y))).mul_const (f y))
      simpa only [V,W,indicator_of_mem Y,normActualHarmonicAnchoredKernel,Function.comp_apply] using Q
    · simpa only [V,W,indicator_of_notMem Y] using (hasDerivAt_const t (0:ℝ))
  have L := hasDerivAt_integral_of_dominated_loc_of_deriv_le Ta
    (Filter.Eventually.of_forall fun t=>(VM t).aestronglyMeasurable) V0 (WM 0).aestronglyMeasurable
    (Filter.Eventually.of_forall Dom) BI (Filter.Eventually.of_forall DD)
  simpa only [V,W,X,zero_smul,add_zero] using L.2

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_far_integral_first_axis_derivative