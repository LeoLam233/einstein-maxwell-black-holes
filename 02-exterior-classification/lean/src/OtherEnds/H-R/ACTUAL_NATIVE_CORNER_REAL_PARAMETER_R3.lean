import TOD6_OTHER_END_ACTUAL_NATIVE_CORNER_KERNEL_CURVE
import TOD6_OTHER_END_ACTUAL_JOINT_CONSTRAINT_NATIVE_KERNEL_DIM_ONE
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A native one-dimensional corner germ has a smooth actual parameter
whose linear coordinate reads it back. This retains the selected
ambient zero locus rather than introducing an unrelated curve. -/
theorem other_end_actual_native_corner_has_real_parameter_and_readback
    (f g : X → ℝ) (x : X) (hf : f x = 0) (hg : g x = 0)
    (hF : ContDiffAt ℝ ∞ f x) (hG : ContDiffAt ℝ ∞ g x)
    (J : (ℝ × ℝ) →L[ℝ] X)
    (hJ : ∀ z, fderiv ℝ (fun w => (f w,g w)) x (J z) = z)
    (hDim : Module.finrank ℝ (fderiv ℝ (fun w => (f w,g w)) x).ker = 1) :
    ∃ (ell : X →L[ℝ] ℝ) (c : ℝ → X),
      c (ell x) = x ∧ (∀ t, ell (c t) = t) ∧ ContDiffAt ℝ ∞ c (ell x) ∧
      (∀ᶠ y in 𝓝 x, (f y = 0 ∧ g y = 0) ↔ c (ell y) = y) := by
  let A := fderiv ℝ (fun w => (f w,g w)) x
  obtain ⟨E,_,b,hb,hCb,hZero⟩ :=
    other_end_actual_native_joint_corner_curve_in_kernel_chart f g x hf hg hF hG J hJ
  let LL : ℝ ≃ₗ[ℝ] ↥A.ker :=
    LinearEquiv.ofFinrankEq ℝ ↥A.ker ((Module.finrank_self ℝ).trans hDim.symm)
  let L : ℝ ≃L[ℝ] A.ker := LL.toContinuousLinearEquiv
  let ell : X →L[ℝ] ℝ := L.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ A.ker (ℝ × ℝ)).comp E.toContinuousLinearMap)
  let c := fun t : ℝ => E.symm (L t,b (L t))
  have hRead (y : X) : L (ell y) = (E y).1 := L.apply_symm_apply _
  have h0 : c (ell x) = x := by
    change E.symm (L (ell x), b (L (ell x))) = x
    rw [hRead,hb,Prod.mk.eta,E.symm_apply_apply]
  have h1 (t : ℝ) : ell (c t) = t := by
    change L.symm (E (E.symm (L t,b (L t)))).1 = t
    rw [E.apply_symm_apply]
    exact L.symm_apply_apply t
  refine ⟨ell,c,h0,h1,?_,?_⟩
  · have hC : ContDiffAt ℝ ∞ b (L (ell x)) := (hRead x).symm ▸ hCb
    exact E.symm.contDiff.contDiffAt.comp _ (L.contDiff.contDiffAt.prodMk
      (hC.comp _ L.contDiff.contDiffAt))
  · filter_upwards [hZero] with y hy
    rw [hy]
    constructor
    · intro h
      change E.symm (L (ell y), b (L (ell y))) = y
      rw [hRead,h,Prod.mk.eta,E.symm_apply_apply]
    · intro h
      have he := congrArg (fun z => (E z).2) h
      change (E (E.symm (L (ell y),b (L (ell y))))).2 = (E y).2 at he
      rwa [E.apply_symm_apply,hRead] at he

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_corner_has_real_parameter_and_readback