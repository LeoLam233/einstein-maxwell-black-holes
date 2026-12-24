import TOD2_NORM_HARMONIC_ACTUAL_LOCAL_LAPLACE_ADD_SPLIT_R4
import TOD2_NORM_HARMONIC_ACTUAL_ANCHOR_TRANSLATION_R2
import TOD2_NORM_HARMONIC_ACTUAL_DISTANT_C2_AND_TRACE_R7
import TOD2_NORM_HARMONIC_ACTUAL_NO_RECENTER_SPLIT_R2
import TOD2_NORM_HARMONIC_TRUE_NEWTON_AFFINE_SCALE_R3

/-! Same-cut moving local inverse. Both pieces are evaluated at
the original receiving point; the only effect of moving the tail
for analysis is an explicitly retained constant. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 950000 in
theorem norm_actual_harmonic_original_anchored_moving_C2_Laplace
    (f χ:SpaceModel→ℝ) (x:SpaceModel) (R δ A:ℝ) (R0:0<R)
    (δ0:0<δ) (δ1:δ<1) (A0:0≤A)
    (F:Measurable f) (W:∀y,|f y|≤A*normHarmonicRadius y^(-(1+δ)))
    (M:Measurable χ) (χ0:∀y,0≤χ y) (χ1:∀y,χ y≤1)
    (P:∀y,‖y‖≤R→χ (x+y)=1)
    (C:Continuous (fun y=>χ y*f y)) (S:HasCompactSupport (fun y=>χ y*f y))
    (N:ContDiff ℝ 2 (graphNewtonConvolution (fun y=>χ y*f y)))
    (T:∀ y,graphNewtonScalarLaplace (graphNewtonConvolution (fun z=>χ z*f z)) y=χ y*f y) :
    let O : Set SpaceModel := {z|‖z‖<R/4}
    let K := fun z=>normActualHarmonicAnchoredNewton f (x+z)
    ContDiffOn ℝ 2 K O ∧ ∀z∈O,graphNewtonScalarLaplace K z=f (x+z) := by
  let u := fun y=>χ y*f y
  let w := fun y=>(1-χ y)*f y
  let w' := fun y=>w (x+y)
  let V := graphNewtonConvolution u
  let Vr := fun z=>V (x+z)
  let O : Set SpaceModel := {z|‖z‖<R/4}
  let B := A*normHarmonicRadius x^(1+δ)
  let D := normActualHarmonicAnchoredDistant R w'
  let K := fun z=>normActualHarmonicAnchoredNewton f (x+z)
  let c := V 0-normActualHarmonicAnchoredNewton w x
  have o : IsOpen O := isOpen_lt continuous_norm continuous_const
  have Hr := norm_actual_harmonic_anchored_split_any_receiving_cutoff f χ δ A δ0 δ1 A0 F W M χ0 χ1
  have Wm : Measurable w := (measurable_const.sub M).mul F
  have Wpm : Measurable w' := Wm.comp (measurable_const.add measurable_id)
  have B0 : 0≤B := mul_nonneg A0 (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _)
  have WH (y:SpaceModel) (Y:R<‖y‖) : |w' y|≤B*‖y‖^(-1-δ) := by
    have Q := norm_actual_harmonic_weighted_translated_power w (1+δ) A (by linarith only [δ0])
      A0 x y (norm_pos_iff.mp (R0.trans Y)) Hr.2.1
    simpa only [w',B,show -1-δ= -(1+δ) by ring] using Q
  have Ye : normActualHarmonicAnchoredNewton w'=D := by
    funext q
    unfold normActualHarmonicAnchoredNewton D normActualHarmonicAnchoredDistant
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases Y:R<‖y‖
    · rw [indicator_of_mem (show y∈{z:SpaceModel|R<‖z‖} from Y)]
    · rw [indicator_of_notMem (show y∉{z:SpaceModel|R<‖z‖} from Y)]
      simp only [w',w,P y (le_of_not_gt Y),sub_self,zero_mul,mul_zero]
  have I (q:SpaceModel) : Integrable (fun y=>normActualHarmonicAnchoredKernel q y*w y) volume :=
    norm_actual_harmonic_weighted_anchored_integrable w δ A δ0 δ1 A0 Wm Hr.2.1 q
  have E : K=(fun z=>Vr z+D z-c) := by
    funext z
    have e := congr_fun Hr.2.2 (x+z)
    have U := norm_actual_harmonic_anchored_compact_eq u C S (x+z)
    have DQ := norm_actual_Harmonic_same_anchored_integral_translate w x z (I (x+z)) (I x)
    rw [Ye] at DQ
    change normActualHarmonicAnchoredNewton f (x+z)=Vr z+D z-c
    change normActualHarmonicAnchoredNewton u (x+z)=Vr z-V 0 at U
    rw [e,U]
    unfold c
    linarith only [DQ]
  have Vc : ContDiff ℝ 2 V := N
  have Vrc : ContDiff ℝ 2 Vr := Vc.comp (contDiff_const.add contDiff_id)
  have Dc := norm_actual_harmonic_distant_C2_zero_trace w' R δ B R0 δ0 B0 Wpm WH
  have LR (z:SpaceModel) : graphNewtonScalarLaplace Vr z=u (x+z) := by
    have Vq : V ∘ normActualNewtonSpatialDilate x 1=fun y=>(1:ℝ)^2*Vr y := by
      funext y
      simp only [Function.comp_apply,normActualNewtonSpatialDilate,Vr,one_smul,one_pow,one_mul]
    change graphNewtonScalarLaplace Vr z=χ (x+z)*f (x+z)
    rw [←T (x+z)]
    unfold graphNewtonScalarLaplace
    apply Finset.sum_congr rfl
    intro i _
    exact (by
      simpa only [normActualNewtonSpatialDilate,one_smul] using
        (norm_actual_Newton_affine_same_Hessian_axis V Vr x 1 one_pos Vc Vrc Vq z i i).symm)
  change ContDiffOn ℝ 2 K O ∧ ∀z∈O,graphNewtonScalarLaplace K z=f (x+z)
  rw [E]
  refine ⟨(Vrc.contDiffOn.add Dc.1).sub contDiffOn_const,?_⟩
  intro z hz
  rw [norm_actual_graph_laplace_sub_const_on_true_open _ c O o z hz (Vrc.contDiffOn.add Dc.1),
    norm_actual_graph_laplace_add_on_true_open _ _ O o z hz Vrc.contDiffOn Dc.1,
    LR,Dc.2 z hz,add_zero]
  have h : ‖z‖<R/4 := hz
  simp only [u,P z (by linarith only [h,R0]),one_mul]

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_original_anchored_moving_C2_Laplace
