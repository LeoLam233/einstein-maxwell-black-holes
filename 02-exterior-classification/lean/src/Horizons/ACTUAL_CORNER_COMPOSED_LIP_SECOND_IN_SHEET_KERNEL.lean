import TOD6_HORIZON_ACTUAL_CORNER_COVARIANT_SECOND_IMMERSION_CHAIN
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem original_corner_composed_lip_second_vector_in_same_sheet_kernel
    (G : Cov2) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (c : SpaceModel → ℝ) (s : E → SpaceModel) (X : E → SpaceTimeModel) (x u v : E)
    (hc : ContDiffAt ℝ ∞ c (s x)) (hs : ContDiffAt ℝ ∞ s x)
    (hEq : X =ᶠ[𝓝 x] ((fun y => z+L (c y,y)) ∘ s))
    (hTG : let a := fun y => z+L (c y,y)
      ∀ j k : SpaceModel, originalCornerAmbientConormal L (fderiv ℝ c (s x))
        (immersionSecond G a (s x) j k) = 0) :
    originalCornerAmbientConormal L (fderiv ℝ c (s x)) (immersionSecond G X x u v) = 0 := by
  let a := fun y => z+L (c y,y)
  have ha : ContDiffAt ℝ ∞ a (s x) :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp (s x) (hc.prodMk contDiffAt_id))
  have hc₁ : ContDiffAt ℝ 1 a (s x) := ha.of_le (by simp)
  have hs₁ : ContDiffAt ℝ 1 s x := hs.of_le (by simp)
  have hC : ∀ᶠ y in 𝓝 (s x), DifferentiableAt ℝ a y :=
    (hc₁.eventually (by simp)).mono (fun _ hy => hy.differentiableAt (by simp))
  have hS : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ s y :=
    (hs₁.eventually (by simp)).mono (fun _ hy => hy.differentiableAt (by simp))
  have hFirst := horizon_actual_hessian_chain_receipt_from_local_differentiability a s x hS
    (hs.continuousAt.tendsto.eventually hC)
  have h := original_corner_covariant_second_immersion_chain_same_chart G a s X x u v ha hs hEq hFirst
  rw [h,map_add,hTG,zero_add]
  let w := fderiv ℝ (fderiv ℝ s) x u v
  have hD : fderiv ℝ a (s x) w = L (fderiv ℝ c (s x) w,w) := by
    have hd := ((L.hasFDerivAt.comp (s x) ((hc.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_id (s x)))).const_add z).fderiv
    exact congrArg (fun f : SpaceModel →L[ℝ] SpaceTimeModel => f w) hd
  change originalCornerAmbientConormal L (fderiv ℝ c (s x)) (fderiv ℝ a (s x) w) = 0
  rw [hD]
  change (L.symm (L (fderiv ℝ c (s x) w,w))).1 -
    fderiv ℝ c (s x) (L.symm (L (fderiv ℝ c (s x) w,w))).2 = 0
  simp only [L.symm_apply_apply,sub_self]

end
end EMClassification
#print axioms EMClassification.original_corner_composed_lip_second_vector_in_same_sheet_kernel
