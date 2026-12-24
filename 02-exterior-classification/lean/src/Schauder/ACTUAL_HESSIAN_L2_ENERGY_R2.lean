import TOD4_HORIZONTAL_CONTACT_ACTUAL_WEAK_SIGN_R2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Newton-Hessian L² identity starts on the actual smooth
compact core. For each pair of Euclidean directions, commuting
the true derivatives and integrating twice gives exactly the
matching diagonal Hessian integrals. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

def graphDir (v : SpaceModel) (u : SpaceModel→ℝ) : SpaceModel→ℝ :=
  fun x=>fderiv ℝ u x v

theorem graphDir_smooth (u : SpaceModel→ℝ) (v : SpaceModel) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (graphDir v u) :=
  (hu.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem graphDir_compact (u : SpaceModel→ℝ) (v : SpaceModel) (hu : HasCompactSupport u) :
    HasCompactSupport (graphDir v u) := hu.fderiv_apply ℝ v

theorem graphActual_compactSmooth_global_lipschitz
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ 1 u) (hK : HasCompactSupport u) :
    ∃ K : NNReal,LipschitzWith K u := by
  have hD : Continuous (fderiv ℝ u) := (hu.fderiv_right (m:=0) (by simp)).continuous
  let S := tsupport (fderiv ℝ u)
  have hs : IsCompact S := hK.fderiv ℝ
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hD.continuousOn
  let B : NNReal := Real.toNNReal |C|
  refine ⟨B,lipschitzWith_of_nnnorm_fderiv_le (hu.differentiable one_ne_zero) ?_⟩
  intro x
  have hB : (B:ℝ)=|C| := Real.coe_toNNReal _ (abs_nonneg _)
  have h : ‖fderiv ℝ u x‖≤(B:ℝ) := by
    rw [hB]
    by_cases hx : x∈S
    · exact (hC x hx).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      positivity
  exact_mod_cast h

theorem actualGraphDir_deriv_commute (u : SpaceModel→ℝ) (a b : SpaceModel)
    (hu : ContDiff ℝ ∞ u) : graphDir a (graphDir b u)=graphDir b (graphDir a u) := by
  have hc (v : SpaceModel) (x : SpaceModel) :
      fderiv ℝ (graphDir v u) x=(ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) x) := by
    have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m:=1) (by simp)).differentiable (by decide) x
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  funext x
  unfold graphDir
  change fderiv ℝ (graphDir b u) x a=fderiv ℝ (graphDir a u) x b
  rw [hc b x,hc a x]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) a b

theorem graphActual_smooth_compact_IBP
    (u v : SpaceModel→ℝ) (a : SpaceModel)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hU : HasCompactSupport u) (hV : HasCompactSupport v) :
    (∫ x,graphDir a u x*v x)= -(∫ x,u x*graphDir a v x) := by
  obtain ⟨C,hC⟩ := graphActual_compactSmooth_global_lipschitz u (hu.of_le (by simp)) hU
  obtain ⟨D,hD⟩ := graphActual_compactSmooth_global_lipschitz v (hv.of_le (by simp)) hV
  exact actualHorizontal_contact_IBP_one u v a C D hC hD hV
    (hu.differentiable (by simp)) (hv.differentiable (by simp))

theorem actualGraph_Hessian_mixed_to_diagonal_L2
    (u : SpaceModel→ℝ) (a b : SpaceModel) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u) :
    (∫ x,(graphDir a (graphDir b u) x)^2)=
      ∫ x,graphDir a (graphDir a u) x*graphDir b (graphDir b u) x := by
  let p := graphDir b u
  let A := graphDir a (graphDir a u)
  let B := graphDir a p
  have hp := graphDir_smooth u b hu
  have hpk := graphDir_compact u b hU
  have hA := graphDir_smooth (graphDir a u) a (graphDir_smooth u a hu)
  have hB := graphDir_smooth p a hp
  have hAk := graphDir_compact (graphDir a u) a (graphDir_compact u a hU)
  have hBk := graphDir_compact p a hpk
  have h₁ := graphActual_smooth_compact_IBP B p a hB hp hBk hpk
  have h₂ := graphActual_smooth_compact_IBP A p b hA hp hAk hpk
  have hComm : graphDir a B=graphDir b A := by
    change graphDir a (graphDir a (graphDir b u))=graphDir b (graphDir a (graphDir a u))
    rw [actualGraphDir_deriv_commute u a b hu]
    exact actualGraphDir_deriv_commute (graphDir a u) a b (graphDir_smooth u a hu)
  rw [hComm,h₂] at h₁
  change (∫ x,(B x)^2)=∫ x,A x*graphDir b p x
  simpa only [neg_inj,pow_two] using h₁.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphActual_compactSmooth_global_lipschitz
#print axioms EMClassification.Tod4.actualGraphDir_deriv_commute
#print axioms EMClassification.Tod4.actualGraph_Hessian_mixed_to_diagonal_L2