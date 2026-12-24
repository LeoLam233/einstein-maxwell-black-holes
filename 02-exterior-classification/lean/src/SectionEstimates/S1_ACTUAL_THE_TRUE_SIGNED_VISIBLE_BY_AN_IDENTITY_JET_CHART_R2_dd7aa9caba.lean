import TOD4_TOD5_S1_ACTUAL_TRUE_TEMPORAL_VERTICAL_PRODUCT_RETAINS_ITS_NATIVE_INVERSE_SMOOTHNESS_AND_ACTUAL_INVERTIBLE_DERIVATIVE
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_NORMALIZED_CORNER_BOX_HAS_ITS_OWN_REGULAR_CLOSED_VISIBLE_SCREEN_AND_EXACT_INTERVAL

open Set Filter Function Topology ContinuousLinearMap Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 2300000 in
/-- The actual noncritical signed gap flattens the exact visible
screen. In the new native coordinates its sign is read by the
original derivative itself. The straightening has identity
first jet at the original corner, preserving its sharp cone
comparison to first order. -/
theorem actualS1_true_noncritical_visible_gap_has_its_own_local_smooth_halfspace_straightening_with_identity_jet
    (h : E→ℝ) (p : E) (h₀ : h p=0) (S : ContDiffAt ℝ ∞ h p)
    (N : fderiv ℝ h p≠0) :
    ∃ e : OpenPartialHomeomorph E E,p∈e.source∧e p=0∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) p ∧
      ContDiffAt ℝ ∞ e p∧ContDiffAt ℝ ∞ e.symm 0 ∧
      ∀ x∈e.source,fderiv ℝ h p (e x)=h x := by
  let A := fderiv ℝ h p
  have direction : ∃ v : E,A v≠0 := by
    by_contra C
    push Not at C
    exact N (ContinuousLinearMap.ext fun v=>C v)
  obtain ⟨u,U⟩ := direction
  let v := (A u)⁻¹•u
  have Av : A v=1 := by
    dsimp only [v]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ U]
  let F : E→E := fun x=>x-p+(h x-A (x-p))•v
  let G : E→ℝ := fun x=>h x-A (x-p)
  let J : ℝ→L[ℝ]E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have AD : HasFDerivAt (fun x=>A (x-p)) A p := by
    have B := A.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
    change HasFDerivAt (fun x=>A (x-p)) (A.comp (ContinuousLinearMap.id ℝ E)) p at B
    rwa [ContinuousLinearMap.comp_id] at B
  have GD : HasFDerivAt G (0 : E→L[ℝ]ℝ) p := by
    have B := (S.differentiableAt (by simp)).hasFDerivAt.sub AD
    change HasFDerivAt G (A-A) p at B
    rwa [sub_self] at B
  have FD : HasFDerivAt F (ContinuousLinearMap.id ℝ E) p := by
    have Q := J.hasFDerivAt.comp p GD
    have R : J.comp (0 : E→L[ℝ]ℝ)=0 := ContinuousLinearMap.ext (fun _=>by simp)
    rw [R] at Q
    have K := ((hasFDerivAt_id p).sub_const p).add Q
    change HasFDerivAt F (ContinuousLinearMap.id ℝ E+0) p at K
    rwa [add_zero] at K
  have GS : ContDiffAt ℝ ∞ G p := S.sub (A.contDiff.contDiffAt.comp p (contDiffAt_id.sub contDiffAt_const))
  have FS : ContDiffAt ℝ ∞ F p := (contDiffAt_id.sub contDiffAt_const).add
    (J.contDiff.contDiffAt.comp p GS)
  have Z : F p=0 := by simp [F,h₀]
  have KL : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap p := FD
  let e := FS.toOpenPartialHomeomorph F KL (by simp)
  have ep : p∈e.source := FS.mem_toOpenPartialHomeomorph_source KL (by simp)
  have iS := FS.to_localInverse KL (by simp)
  refine ⟨e,ep,Z,FD,FS,?_,?_⟩
  · rw [←Z]
    exact iS
  · intro x _
    change A (x-p+(h x-A (x-p))•v)=h x
    rw [map_add,map_smul,smul_eq_mul,Av,mul_one]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_noncritical_visible_gap_has_its_own_local_smooth_halfspace_straightening_with_identity_jet
