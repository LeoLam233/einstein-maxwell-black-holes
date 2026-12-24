import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem ActualChartIVP.exp_deriv_rest {G : Cov2} {O : Set SpaceTimeModel}
    {z : SpaceTimeModel} (A : ActualChartIVP G O z) :
    HasFDerivAt A.exp
      ((ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel) +
        (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel)) (z,0) := by
  have h := A.joint_deriv_rest.snd
  exact h

/-- The tube's actual derivative is the sum of its base and velocity
jets, both read in the same spacetime chart. If those columns form a
true null frame, the exact prescribed derivative gives the local inverse. -/
theorem ActualChartIVP.exp_launch_local_inverse {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)
    (F W : E → SpaceTimeModel) {p : E}
    (hF : ContDiffAt ℝ (1+1) F p) (hW : ContDiffAt ℝ (1+1) W p)
    (hFp : F p = z) (hWp : W p = 0)
    (e₀ : E ≃L[ℝ] SpaceTimeModel)
    (hCols : fderiv ℝ F p + fderiv ℝ W p = e₀.toContinuousLinearMap) :
    ∃ e : OpenPartialHomeomorph E SpaceTimeModel,
      (∀ x, e x = A.exp (F x,W x)) ∧ p ∈ e.source ∧ z ∈ e.target ∧
      ContDiffAt ℝ (1+1) e.symm z := by
  let J := fun x => (F x,W x)
  let Ψ := A.exp ∘ J
  have hp : J p = (z,0) := Prod.ext hFp hWp
  have hJa : ContDiffAt ℝ (1+1) J p := hF.prodMk hW
  have hd' : ContDiffAt ℝ (1+1) A.exp (J p) := by
    rw [hp]
    exact (A.joint_regular A.domain_mem).snd
  have hd : ContDiffAt ℝ (1+1) Ψ p := hd'.comp p hJa
  have hE' := A.exp_deriv_rest
  have hE : HasFDerivAt A.exp _ (J p) := hp.symm ▸ hE'
  have hJ := (hF.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (hW.differentiableAt (by norm_num)).hasFDerivAt
  have hj := hE.comp p hJ
  have hJread : ((ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel) +
      (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel)).comp
      ((fderiv ℝ F p).prod (fderiv ℝ W p)) =
      fderiv ℝ F p + fderiv ℝ W p := by
    ext x : 1
    rfl
  rw [hJread,hCols] at hj
  have he : HasFDerivAt Ψ e₀.toContinuousLinearMap p := hj
  have hr : Ψ p = z := by
    change A.exp (J p) = z
    rw [hp]
    exact congrArg Prod.snd A.joint_rest
  let e := hd.toOpenPartialHomeomorph Ψ he (by decide)
  refine ⟨e,fun _ => rfl,hd.mem_toOpenPartialHomeomorph_source he (by decide),?_,?_⟩
  · rw [←hr]
    exact hd.image_mem_toOpenPartialHomeomorph_target he (by decide)
  · rw [←hr]
    exact hd.to_localInverse he (by decide)

end
end EMClassification
#print axioms EMClassification.ActualChartIVP.exp_deriv_rest
#print axioms EMClassification.ActualChartIVP.exp_launch_local_inverse