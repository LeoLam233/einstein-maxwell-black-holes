import C30RSeatSpin.OriginalPhysicalTheSameScaledPrimitiveLimitsGiveTheActualUniformPositiveFinalHorizontalCylinderGramR3
import C30RTod6OneFixedPhysicalCutoffTurnsTheTrueLocalUniformJetsAndSubcriticalHeightIntoAllInteriorDerivativeRatesOfTheVerySameGraph
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic SpinClifford StationaryTransform StationaryRicci ChartCovariance KNConverse Recovery
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "R" => NativeOriginalEndGramParameters

/-- Smoothness of the very Gram used by the Gauss section does not need
an inverse spacetime matrix: the only denominator is its original rank gap. -/
private theorem smoothActualFourBil6 (u v : R → E) (us : ContDiff ℝ ∞ u) (vs : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p => sameEndCylinderUseOriginalMatrix p (u p) (v p)) := by
  unfold sameEndCylinderUseOriginalMatrix
  simp_rw [chartB_eval]
  have coef (i j : Ix4) : ContDiff ℝ ∞ (fun p : R => p.1 i j) := by
    have J : ContDiff ℝ ∞ (fun x : Ix4→ℝ => x j) := (show (Ix4→ℝ) →L[ℝ] ℝ from ContinuousLinearMap.proj j).contDiff
    have I : ContDiff ℝ ∞ (fun x : Matrix Ix4 Ix4 ℝ => x i) := (show (Matrix Ix4 Ix4 ℝ) →L[ℝ] (Ix4→ℝ) from ContinuousLinearMap.proj i).contDiff
    exact (J.comp I).comp contDiff_fst
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (coef i j).mul (((axisRead i).contDiff.comp us).mul ((axisRead j).contDiff.comp vs))

theorem c30rTod6_the_actual_induced_horizontal_Gram_of_a_true_written_end_is_jointly_smooth_in_all_its_same_physical_primitives_where_its_original_rank_gap_is_positive :
    let S := {p:R | 0 < sameEndCylinderOriginalNormGap p}
    IsOpen S ∧ ContDiffOn ℝ ∞ nativeOriginalEndSameScaledGram S := by
  intro S
  have tc : ContDiff ℝ ∞ (fun p : R=>p.2.1) := contDiff_fst.comp contDiff_snd
  have pc (i : Ix3) : ContDiff ℝ ∞ (fun p : R=>p.2.2.1 i) := by
    have pr : ContDiff ℝ ∞ (fun q : Ix3→E => q i) := (show (Ix3→E) →L[ℝ] E from ContinuousLinearMap.proj i).contDiff
    exact pr.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have q : ContDiff ℝ ∞ sameEndCylinderOriginalNormGap := contDiff_const.add (smoothActualFourBil6 _ _ tc tc)
  have z : ContDiff ℝ ∞ (fun p : R => p.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have re : ContDiff ℝ ∞ (fun p : R => p.2.2.2.re) := Complex.reCLM.contDiff.comp z
  have im : ContDiff ℝ ∞ (fun p : R => p.2.2.2.im) := Complex.imCLM.contDiff.comp z
  have U : ContDiff ℝ ∞ (fun p : R=>Complex.normSq p.2.2.2) := by
    simp_rw [Complex.normSq_apply]
    exact (re.mul re).add (im.mul im)
  refine ⟨the_written_horizontal_matrix_is_continuous_in_its_same_native_primitives_where_the_original_rank_gap_is_positive.1,?_⟩
  apply contDiffOn_pi.2
  intro i
  apply contDiffOn_pi.2
  intro j
  simp only [nativeOriginalEndSameScaledGram,the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
  have num : ContDiff ℝ ∞ (fun p:R => (2:ℝ)+sameEndCylinderUseOriginalMatrix p p.2.1 p.2.1) :=
    contDiff_const.add (smoothActualFourBil6 _ _ tc tc)
  have den : ContDiff ℝ ∞ (fun p:R => sameEndCylinderOriginalNormGap p^2) := q.pow 2
  have c : ContDiffOn ℝ ∞ (fun p => (2+sameEndCylinderUseOriginalMatrix p p.2.1 p.2.1)/sameEndCylinderOriginalNormGap p^2) S :=
    num.contDiffOn.div den.contDiffOn (fun p pp => (pow_pos (show 0<sameEndCylinderOriginalNormGap p from pp) 2).ne')
  exact U.contDiffOn.mul ((smoothActualFourBil6 _ _ (pc i) (pc j)).contDiffOn.sub
    ((c.mul (smoothActualFourBil6 _ _ tc (pc i)).contDiffOn).mul (smoothActualFourBil6 _ _ tc (pc j)).contDiffOn))


/-- The true positive lapse may vanish only in the limit of the end, so no
lower bound for the lapse itself is used in differentiating its signed formula. -/
private theorem trueSignedConormalGerm6 {X : Type*} [TopologicalSpace X]
    (P N A : X → ℝ) (x : X) (a : ContinuousAt A x)
    (hp : ∀ᶠ y in 𝓝 x, 0 < P y) (hn : ∀ᶠ y in 𝓝 x, 0 < N y)
    (same : ∀ᶠ y in 𝓝 x, P y * (N y)^2 = (A y)^2) :
    (N =ᶠ[𝓝 x] fun y => A y / Real.sqrt (P y)) ∨
      (N =ᶠ[𝓝 x] fun y => -(A y / Real.sqrt (P y))) := by
  have a0 : A x ≠ 0 := by
    have h := same.self_of_nhds
    have p : 0 < P x * (N x)^2 := mul_pos hp.self_of_nhds (sq_pos_of_pos hn.self_of_nhds)
    intro h0
    rw [h, h0] at p
    norm_num at p
  have eq' : N =ᶠ[𝓝 x] fun y => |A y| / Real.sqrt (P y) := by
    filter_upwards [hp, hn, same] with y py ny hy
    have hs : (N y * Real.sqrt (P y))^2 = (A y)^2 := by
      rw [mul_pow, Real.sq_sqrt py.le, mul_comm, hy]
    have hs' := congrArg Real.sqrt hs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
      abs_of_pos (mul_pos ny (Real.sqrt_pos.mpr py))] at hs'
    exact (eq_div_iff (Real.sqrt_pos.mpr py).ne').2 hs'
  rcases lt_or_gt_of_ne a0 with neg | pos
  · right
    filter_upwards [eq', a.eventually (gt_mem_nhds neg)] with y ey ay
    simpa only [abs_of_neg ay, neg_div] using ey
  · left
    filter_upwards [eq', a.eventually (lt_mem_nhds pos)] with y ey ay
    simpa only [abs_of_pos ay] using ey

/-- This signed representative works on each actual interior germ, however
small its positive lapse is. Its derivatives never differentiate through a
zero of an absolute value, nor invert the lapse. -/
theorem c30rTod6_the_actual_positive_lapse_has_a_smooth_signed_scalar_read_on_its_physical_germ_without_a_lower_bound_on_that_lapse
    {X:Type*}[TopologicalSpace X](P N A:X→ℝ)(x:X)(a:ContinuousAt A x)
    (hp:∀ᶠy in 𝓝 x,0<P y)(hn:∀ᶠy in 𝓝 x,0<N y)(eqn:∀ᶠy in 𝓝 x,P y*(N y)^2=(A y)^2) :
    ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>z.2 / Real.sqrt z.1) {z|0<z.1} ∧
    ((N =ᶠ[𝓝 x] fun y=>A y / Real.sqrt (P y)) ∨
     (N =ᶠ[𝓝 x] fun y=>-(A y / Real.sqrt (P y)))) := by
  refine ⟨?_,trueSignedConormalGerm6 P N A x a hp hn eqn⟩
  apply contDiff_snd.contDiffOn.div
  · exact contDiff_fst.contDiffOn.sqrt (fun z hz => (show 0<z.1 from hz).ne')
  · intro z hz
    exact (Real.sqrt_pos.mpr hz).ne'
end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_actual_induced_horizontal_Gram_of_a_true_written_end_is_jointly_smooth_in_all_its_same_physical_primitives_where_its_original_rank_gap_is_positive
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_actual_positive_lapse_has_a_smooth_signed_scalar_read_on_its_physical_germ_without_a_lower_bound_on_that_lapse
