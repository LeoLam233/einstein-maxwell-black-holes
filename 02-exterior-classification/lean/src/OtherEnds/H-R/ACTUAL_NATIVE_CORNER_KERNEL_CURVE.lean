import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_KERNEL_PRODUCT
import TOD6_OTHER_END_ACTUAL_JOINT_CUT_CORNER_SMOOTH_ZERO_GERM
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Given the two true native constraint functions and the exact
rank-two physical transverse derivative, build the actual common
kernel chart and the simultaneous smooth zero locus. This chart
is produced, rather than a corner curve postulated by the caller. -/
theorem other_end_actual_native_joint_corner_curve_in_kernel_chart
    (f g : X → ℝ) (x : X) (hf : f x = 0) (hg : g x = 0)
    (hF : ContDiffAt ℝ ∞ f x) (hG : ContDiffAt ℝ ∞ g x)
    (J : (ℝ × ℝ) →L[ℝ] X)
    (hJ : ∀ y, fderiv ℝ (fun w => (f w,g w)) x (J y) = y) :
    let A := fderiv ℝ (fun w => (f w,g w)) x
    ∃ E : X ≃L[ℝ] (A.ker × (ℝ × ℝ)),
      (∀ w, (E w).2 = A w) ∧
      ∃ b : A.ker → ℝ × ℝ,
        b (E x).1 = (E x).2 ∧ ContDiffAt ℝ ∞ b (E x).1 ∧
          ∀ᶠ y in 𝓝 x, (f y = 0 ∧ g y = 0) ↔ b (E y).1 = (E y).2 := by
  dsimp only
  let F := fun w : X => (f w,g w)
  let A := fderiv ℝ F x
  obtain ⟨E,hE,_,hV⟩ := other_end_actual_joint_constraint_right_inverse_gives_same_kernel_product A J hJ
  let z := E x
  have hz : E.symm z = x := E.symm_apply_apply x
  have hfc : ContDiffAt ℝ ∞ (f ∘ E.symm) z := by
    exact (hz.symm ▸ hF).comp z E.symm.contDiff.contDiffAt
  have hgc : ContDiffAt ℝ ∞ (g ∘ E.symm) z := by
    exact (hz.symm ▸ hG).comp z E.symm.contDiff.contDiffAt
  have hA : HasFDerivAt F A (E.symm z) := by
    rw [hz]
    exact ((hF.prodMk hG).differentiableAt (by simp)).hasFDerivAt
  have hChain := (hA.comp z E.symm.hasFDerivAt).fderiv
  have hId : ((fderiv ℝ (fun w => ((f ∘ E.symm) w,(g ∘ E.symm) w)) z).comp
      (ContinuousLinearMap.inr ℝ A.ker (ℝ × ℝ))) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply DFunLike.ext
    intro y
    change fderiv ℝ (F ∘ E.symm) z (0,y) = y
    rw [hChain]
    change A (E.symm (0,y)) = y
    rw [hV]
    exact hJ y
  have hInv : ((fderiv ℝ (fun w => ((f ∘ E.symm) w,(g ∘ E.symm) w)) z).comp
      (ContinuousLinearMap.inr ℝ A.ker (ℝ × ℝ))).IsInvertible := by
    rw [hId]
    exact ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ),rfl⟩
  have hf₀ : (f ∘ E.symm) z = 0 := by rwa [Function.comp_apply,hz]
  have hg₀ : (g ∘ E.symm) z = 0 := by rwa [Function.comp_apply,hz]
  obtain ⟨b,hb,hC,hRead⟩ :=
    other_end_actual_joint_cut_corner_has_same_smooth_zero_germ
      (f ∘ E.symm) (g ∘ E.symm) z.1 z.2 hf₀ hg₀ hfc hgc hInv
  refine ⟨E,hE,b,hb,hC,?_⟩
  filter_upwards [(E.continuous.tendsto x).eventually hRead] with y hy
  simpa only [Function.comp_apply,E.symm_apply_apply] using hy

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_joint_corner_curve_in_kernel_chart
