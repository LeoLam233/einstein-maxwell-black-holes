import TOD4_CORNER_ACTUAL_S1_SIGNED_EXACT_PROJECTION_TEST
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A compact exact test moves one center of an actual product
density along a written coordinate axis. It can be pulled
through an actual projection even at its critical points. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualOriginalProjectionAxisTestDensity
    (i : Ix3) (ρ : ℝ→ℝ) (Q : SpaceModel→ℝ) (c : ℝ) (x : SpaceModel) : ℝ :=
  Q x*ρ (x i-c)

def actualOriginalProjectionTranslatedCompactPrimitive
    (i : Ix3) (B : ℝ→ℝ) (Q : SpaceModel→ℝ) (c d : ℝ) (x : SpaceModel) : Tangent :=
  fun j=>if j=i then Q x*(B (x i-c)-B (x i-d)) else 0

theorem actualOriginalProjection_same_axis_translated_bumps_are_exact
    (i : Ix3) (ρ B : ℝ→ℝ) (Q : SpaceModel→ℝ) (c d : ℝ)
    (P : ∀ t,HasDerivAt B (ρ t) t) (x : SpaceModel)
    (q : DifferentiableAt ℝ Q x) (orth : fderiv ℝ Q x (endUnitAxis i)=0) :
    actualSpatialCoordinateDivergence (actualOriginalProjectionTranslatedCompactPrimitive i B Q c d) x=
      actualOriginalProjectionAxisTestDensity i ρ Q c x-
        actualOriginalProjectionAxisTestDensity i ρ Q d x := by
  let e : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have H (t : ℝ) : HasFDerivAt (fun y : SpaceModel=>y i-t) e x := e.hasFDerivAt.sub_const t
  have D (t : ℝ) : HasFDerivAt (fun y : SpaceModel=>B (y i-t)) (ρ (x i-t) • e) x := by
    have h := (P (x i-t)).hasFDerivAt.comp x (H t)
    have L : (ContinuousLinearMap.toSpanSingleton ℝ (ρ (x i-t))).comp e=ρ (x i-t) • e := by
      apply ContinuousLinearMap.ext
      intro v
      change e v*ρ (x i-t)=ρ (x i-t)*e v
      exact mul_comm _ _
    rw [L] at h
    exact h
  have E : e (endUnitAxis i)=1 := by
    simp [e,endUnitAxis]
  have dq := (q.hasFDerivAt.mul ((D c).sub (D d))).fderiv
  unfold actualSpatialCoordinateDivergence
  rw [Finset.sum_eq_single i]
  · unfold normCutSpatialPartial
    change fderiv ℝ (fun y=>if i=i then Q y*(B (y i-c)-B (y i-d)) else 0) x (endUnitAxis i)=_
    have e' : (fun y : SpaceModel=>if i=i then Q y*(B (y i-c)-B (y i-d)) else 0)=
        Q*((fun y=>B (y i-c))-(fun y=>B (y i-d))) := by
      funext y
      simp
    rw [e',dq]
    simp only [_root_.add_apply,_root_.smul_apply,_root_.sub_apply,E,orth,smul_eq_mul,mul_one,mul_zero,add_zero,
      actualOriginalProjectionAxisTestDensity]
    ring
  · intro j _ ne
    unfold normCutSpatialPartial
    change fderiv ℝ (fun y=>if j=i then Q y*(B (y i-c)-B (y i-d)) else 0) x (endUnitAxis j)=0
    simp [ne]
  · exact fun N=>(N (Finset.mem_univ i)).elim

theorem actualOriginalProjection_axis_translation_retains_that_compact_support
    (i : Ix3) (B : ℝ→ℝ) (Q : SpaceModel→ℝ) (c d : ℝ)
    (K : Set SpaceModel)
    (inside : ∀ x∉K,Q x=0 ∨ B (x i-c)=B (x i-d)) :
    ∀ x∉K,actualOriginalProjectionTranslatedCompactPrimitive i B Q c d x=0 := by
  intro x X
  funext j
  rcases inside x X with h|h
  · simp [actualOriginalProjectionTranslatedCompactPrimitive,h]
  · simp [actualOriginalProjectionTranslatedCompactPrimitive,h]

theorem actualOriginalProjection_actual_same_map_keeps_one_axis_test_pairing
    (F : SpaceModel→SpaceModel) (dF : ContDiff ℝ 2 F)
    (i : Ix3) (ρ B : ℝ→ℝ) (Q : SpaceModel→ℝ) (c d : ℝ)
    (P : ∀ t,HasDerivAt B (ρ t) t) (b : ContDiff ℝ 1 B) (q : ContDiff ℝ 1 Q)
    (orth : ∀ x,fderiv ℝ Q x (endUnitAxis i)=0)
    (K : Set SpaceModel) (CK : IsCompact (F⁻¹'K)) (closed : IsClosed (F⁻¹'K))
    (inside : ∀ x∉K,Q x=0 ∨ B (x i-c)=B (x i-d))
    (jC : Integrable (fun x=>(actualSpatialJacobian F x).det*
      actualOriginalProjectionAxisTestDensity i ρ Q c (F x)))
    (jD : Integrable (fun x=>(actualSpatialJacobian F x).det*
      actualOriginalProjectionAxisTestDensity i ρ Q d (F x))) :
    (∫ x,(actualSpatialJacobian F x).det*actualOriginalProjectionAxisTestDensity i ρ Q c (F x))=
      ∫ x,(actualSpatialJacobian F x).det*actualOriginalProjectionAxisTestDensity i ρ Q d (F x) := by
  let U := actualOriginalProjectionTranslatedCompactPrimitive i B Q c d
  let rL : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have r : ContDiff ℝ 1 (fun x : SpaceModel=>x i) := rL.contDiff
  have s (j : Ix3) : ContDiff ℝ 1 (fun x=>U x j) := by
    by_cases h : j=i
    · simp only [U,actualOriginalProjectionTranslatedCompactPrimitive,h,ite_true]
      exact q.mul ((b.comp (r.sub (contDiff_const (c:=c)))).sub (b.comp (r.sub (contDiff_const (c:=d)))))
    · simp only [U,actualOriginalProjectionTranslatedCompactPrimitive,h,ite_false]
      exact contDiff_const
  have E (x : SpaceModel) := actualOriginalProjection_same_axis_translated_bumps_are_exact i ρ B Q c d P
    x (q.differentiable one_ne_zero x) (orth x)
  have I := actualOriginalProjection_same_C2_map_signed_exact_test_vanishes F dF U s K CK closed
    (actualOriginalProjection_axis_translation_retains_that_compact_support i B Q c d K inside)
  change (∫ x,(actualSpatialJacobian F x).det*actualSpatialCoordinateDivergence
    (actualOriginalProjectionTranslatedCompactPrimitive i B Q c d) (F x))=0 at I
  simp_rw [E,mul_sub] at I
  rw [integral_sub jC jD] at I
  exact sub_eq_zero.mp I

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalProjection_same_axis_translated_bumps_are_exact
#print axioms EMClassification.Tod4.actualOriginalProjection_axis_translation_retains_that_compact_support
#print axioms EMClassification.Tod4.actualOriginalProjection_actual_same_map_keeps_one_axis_test_pairing
