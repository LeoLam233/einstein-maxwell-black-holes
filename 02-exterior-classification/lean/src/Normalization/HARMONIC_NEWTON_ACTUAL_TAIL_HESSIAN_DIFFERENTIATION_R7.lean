import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_TAIL_AXIS_DIFFERENTIATION_R6
import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_HESSIAN_FAR_POINT_R5

/-! Exact second derivatives of the genuine distant part of the
same anchored Newton integral. The actual off-pole trace vanishes. -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open Tod4 Tod3.RestNewton
open scoped ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_far_integral_second_axis_derivative
    (f:SpaceModel→ℝ) (x:SpaceModel) (i j:Ix3) (R δ C:ℝ)
    (Rp:0<R) (RX:‖x‖≤R/4) (D0:0<δ) (C0:0≤C)
    (Fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ)) :
    let S : Set SpaceModel := {y|R<‖y‖}
    HasDerivAt
      (fun t:ℝ=>∫ y,(S.indicator (fun z=>graphNewtonGradient
        (x+t • endUnitAxis j-z) i*f z)) y)
      (∫ y,(S.indicator (fun z=>graphNewtonHessian (x-z) i j*f z)) y) 0 := by
  let S : Set SpaceModel := {y|R<‖y‖}
  let a := endUnitAxis j
  let X := fun t:ℝ=>x+t • a
  let V := fun (t:ℝ)=> S.indicator (fun y=>graphNewtonGradient (X t-y) i*f y)
  let W := fun (t:ℝ)=> S.indicator (fun y=>graphNewtonHessian (X t-y) i j*f y)
  let B := fun y:SpaceModel=>(32*graphNewtonScale*C)*actualRestRadialTail R (-4-δ) ‖y‖
  let T := Ioo (-(R/4)) (R/4)
  have Ta : T∈𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have Sa : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have a1 : ‖a‖=1 := by
    simpa only [a,one_smul] using (actual_rest_axis_length_and_slot 1 zero_le_one j j).1
  have Xb (t:ℝ) (ht:t∈T) : 2*‖X t‖≤R := by
    have L := norm_add_le x (t • a)
    rw [norm_smul,Real.norm_eq_abs,a1,mul_one] at L
    have Ht : |t|≤R/4 := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    exact (mul_le_mul_of_nonneg_left L (by norm_num)).trans (by linarith only [RX,Ht])
  let L (k:Ix3) : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) k
  have lm (k:Ix3) : Measurable (fun z:SpaceModel=>z k) := (L k).continuous.measurable
  have powm (k:ℕ) : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(k:ℝ)/2:ℝ)) := by
    have E : (fun z:SpaceModel=>(graphNewtonQ z)^(-(k:ℝ)/2:ℝ))=
        (fun z:SpaceModel=>(‖z‖^k)⁻¹) := by
      funext z
      rw [actualNewton_q_rpow_length,show (2:ℝ)*(-(k:ℝ)/2)= -(k:ℝ) by ring,
        Real.rpow_neg (norm_nonneg z)]
      exact congrArg (fun q:ℝ=>q⁻¹) (Real.rpow_natCast ‖z‖ k)
    rw [E]
    exact (measurable_norm.pow_const _).inv
  have g3 : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(3/2):ℝ)) := by
    convert powm 3 using 1
    norm_num
  have g5 : Measurable (fun z:SpaceModel=>(graphNewtonQ z)^(-(5/2):ℝ)) := by
    convert powm 5 using 1
    norm_num
  have gm : Measurable (fun z:SpaceModel=>graphNewtonGradient z i) :=
    (measurable_const.mul g3).mul (lm i)
  have hm : Measurable (fun z:SpaceModel=>graphNewtonHessian z i j) := by
    unfold graphNewtonHessian
    exact measurable_const.mul ((g3.mul measurable_const).sub
      (((measurable_const.mul g5).mul (lm i)).mul (lm j)))
  have VM (t:ℝ) : Measurable (V t) :=
    ((gm.comp (measurable_const.sub measurable_id)).mul Fm).indicator Sa
  have WM (t:ℝ) : Measurable (W t) :=
    ((hm.comp (measurable_const.sub measurable_id)).mul Fm).indicator Sa
  have V0 : Integrable (V 0) volume := (norm_actual_gradient_source_far_tail f (X 0) i R δ C Rp
    (by dsimp [X];rw [zero_smul,add_zero];linarith only [RX,Rp]) D0 C0 Fm H).1
  have BI : Integrable B volume := (actual_rest_true_radial_power_tail_integrable R (-4-δ) Rp
    (by linarith)).1.const_mul _
  have Dom (y:SpaceModel) (t:ℝ) (ht:t∈T) : ‖W t y‖≤B y := by
    by_cases Y:y∈S
    · have y0 : 0<‖y‖ := Rp.trans Y
      rw [show W t y=graphNewtonHessian (X t-y) i j*f y from indicator_of_mem Y _,
        show B y=(32*graphNewtonScale*C)*‖y‖^(-4-δ) from congrArg
          (fun v:ℝ=>(32*graphNewtonScale*C)*v) (indicator_of_mem (show ‖y‖∈Ioi R from Y) _),
        Real.norm_eq_abs,abs_mul]
      calc
        _≤(32*graphNewtonScale*‖y‖^(-3:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (norm_actual_harmonic_hessian_kernel_far_point _ y i j y0
            ((Xb t ht).trans Y.le)) (H y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
        _=_ := by
          rw [←show (-3:ℝ)+(-1-δ)= -4-δ by ring,Real.rpow_add y0]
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
      have G : DifferentiableAt ℝ (fun z=>graphNewtonGradient z i) (X t-y) :=
        (((actualGraphNewtonQ_rpow (X t-y) a (-(3/2):ℝ) Z).const_mul
          graphNewtonScale).mul (L i).hasFDerivAt).differentiableAt
      have P := G.hasFDerivAt.comp_hasDerivAt t ((DX t).sub_const y)
      have J : fderiv ℝ (fun z=>graphNewtonGradient z i) (X t-y) a =
          graphNewtonHessian (X t-y) i j := actualGraphNewtonGradient_second _ i j Z
      rw [J] at P
      simpa only [V,W,indicator_of_mem Y,Function.comp_apply] using P.mul_const (f y)
    · simpa only [V,W,indicator_of_notMem Y] using (hasDerivAt_const t (0:ℝ))
  have LL := hasDerivAt_integral_of_dominated_loc_of_deriv_le Ta
    (Filter.Eventually.of_forall fun t=>(VM t).aestronglyMeasurable) V0 (WM 0).aestronglyMeasurable
    (Filter.Eventually.of_forall Dom) BI (Filter.Eventually.of_forall DD)
  simpa only [V,W,X,zero_smul,add_zero] using LL.2

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_far_integral_second_axis_derivative
