import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_FIRST_JET_BASE_R4
import TOD6_HORIZON_ACTUAL_HESSIAN_CHAIN_LOCAL_REPORT

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Fixed same-physical projection on both Hessian slots. -/
def originalCornerPullHessian
    (A : OriginalCornerVerticalDomain →L[ℝ] SpaceModel) (H : OriginalCornerHessSlot) :
    OriginalCornerVerticalHessian :=
  ((ContinuousLinearMap.compL ℝ OriginalCornerVerticalDomain SpaceModel ℝ).flip A).comp (H.comp A)

theorem original_corner_pull_Hessian_smooth
    (A : OriginalCornerVerticalDomain →L[ℝ] SpaceModel) :
    ContDiff ℝ ∞ (originalCornerPullHessian A) := by
  unfold originalCornerPullHessian
  exact contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)

/-- Equality in the full true derivative norm, not only in
individual directions: the spatial height under the fixed physical
axis split has the pulled original Hessian. -/
theorem original_corner_fixed_axis_same_full_Hessian_read
    (A : OriginalCornerVerticalDomain →L[ℝ] SpaceModel)
    (b : SpaceModel → ℝ) (x : OriginalCornerVerticalDomain) (hB : ContDiffAt ℝ (1+1) b (A x)) :
    fderiv ℝ (fderiv ℝ (b ∘ A)) x = originalCornerPullHessian A (fderiv ℝ (fderiv ℝ b) (A x)) := by
  let R : (SpaceModel →L[ℝ] ℝ) →L[ℝ] (OriginalCornerVerticalDomain →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ OriginalCornerVerticalDomain SpaceModel ℝ).flip A
  have hNearB : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ b (A y) :=
    A.continuous.continuousAt.tendsto.eventually ((hB.eventually (by decide)).mono
      (fun z hz => hz.differentiableAt (by decide)))
  have hNear : (fderiv ℝ (b ∘ A)) =ᶠ[𝓝 x] fun y => R (fderiv ℝ b (A y)) := by
    filter_upwards [hNearB] with y hy
    exact (hy.hasFDerivAt.comp y A.hasFDerivAt).fderiv
  have hPrime : DifferentiableAt ℝ (fderiv ℝ b) (A x) :=
    hB.fderiv_right_succ.differentiableAt (by decide)
  have h := R.hasFDerivAt.comp x (hPrime.hasFDerivAt.comp x A.hasFDerivAt)
  exact hNear.fderiv_eq.trans h.fderiv

/-- The transformed F for the actual Lipschitz epigraph consumes
the unmodified original first jet from the same physical charts. -/
theorem original_corner_true_vertical_extension_rhs
    (axis : SpaceModel) (F : OriginalCornerFirstJet → OriginalCornerHessSlot)
    (hF : ContDiff ℝ ∞ F) :
    ∃ Q : OriginalCornerVerticalDomain × OriginalCornerVerticalJet → OriginalCornerVerticalHessian,
      ContDiff ℝ ∞ Q ∧
      ∀ (b : SpaceModel → ℝ) (x : OriginalCornerVerticalDomain),
        ContDiffAt ℝ (1+1) b (originalCornerVerticalAffine axis x) →
        fderiv ℝ (fderiv ℝ b) (originalCornerVerticalAffine axis x) =
          F (originalCornerVerticalAffine axis x,b (originalCornerVerticalAffine axis x),
            fderiv ℝ b (originalCornerVerticalAffine axis x)) →
        let f := b ∘ originalCornerVerticalAffine axis
        fderiv ℝ (fderiv ℝ f) x = Q (x,normOriginalWedgeFirstJet f x) := by
  let A := originalCornerVerticalAffine axis
  let J := fun x : OriginalCornerVerticalDomain × OriginalCornerVerticalJet =>
    (A x.1,x.2.1,originalCornerVerticalSlopeRead x.2.2)
  let Q := originalCornerPullHessian A ∘ F ∘ J
  have hS : ContDiff ℝ ∞ (fun x : OriginalCornerVerticalDomain × OriginalCornerVerticalJet =>
      originalCornerVerticalSlopeRead x.2.2) := (contDiff_snd.comp contDiff_snd).clm_comp contDiff_const
  have hJ : ContDiff ℝ ∞ J :=
    (A.contDiff.comp contDiff_fst).prodMk ((contDiff_fst.comp contDiff_snd).prodMk hS)
  refine ⟨Q,(original_corner_pull_Hessian_smooth A).comp (hF.comp hJ),?_⟩
  intro b x hb hOriginal
  change fderiv ℝ (fderiv ℝ (b ∘ A)) x = Q (x,normOriginalWedgeFirstJet (b ∘ A) x)
  have hOriginal' : fderiv ℝ (fderiv ℝ b) (A x) = F (A x,b (A x),fderiv ℝ b (A x)) := hOriginal
  rw [original_corner_fixed_axis_same_full_Hessian_read A b x hb,hOriginal']
  change originalCornerPullHessian A (F (A x,b (A x),fderiv ℝ b (A x))) =
    originalCornerPullHessian A
      (F (A x,b (A x),originalCornerVerticalSlopeRead (fderiv ℝ (b ∘ A) x)))
  rw [original_corner_vertical_true_slope_recovery axis b x (hb.differentiableAt (by decide))]

end
end EMClassification
#print axioms EMClassification.original_corner_pull_Hessian_smooth
#print axioms EMClassification.original_corner_fixed_axis_same_full_Hessian_read
#print axioms EMClassification.original_corner_true_vertical_extension_rhs
