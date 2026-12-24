import TOD6_OTHER_END_ACTUAL_SAME_LABEL_PROJECTED_PRESSURE_LOCAL_LIPSCHITZ_R2
import TOD6_OTHER_END_ACTUAL_CENTER_PRESSURE_VERTICAL_POSITIVE_WINDOW
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The one fixed physical inward direction is still strictly inward
for both continued scalar fields at all sufficiently close maximum
roots, even where only one constraint is active. -/
theorem other_end_actual_same_positive_axis_and_signed_side_persist_at_close_roots
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (A : Set M)
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (x e : SpaceModel)
    (f g : SpaceModel → ℝ) (s t : LabelPlane → ℝ)
    (hs0 : s 0 = 0) (ht0 : t 0 = 0)
    (hs : ContinuousAt s 0) (ht : ContinuousAt t 0)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hF : 0 < fderiv ℝ f x e) (hG : 0 < fderiv ℝ g x e)
    (hSign : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ 0 < f y ∧ 0 < g y) :
    let R := fun y : LabelPlane => x+E (y,max (s y) (t y))
    ∀ᶠ y in 𝓝 (0:LabelPlane),
      DifferentiableAt ℝ f (R y) ∧ DifferentiableAt ℝ g (R y) ∧
      0 < fderiv ℝ f (R y) e ∧ 0 < fderiv ℝ g (R y) e ∧
      (∀ᶠ q in 𝓝 (R y), j q ∈ A ↔ 0 < f q ∧ 0 < g q) := by
  intro R
  have hR0 : R 0 = x := by simp [R,hs0,ht0,←Prod.zero_eq_mk]
  have hRc : ContinuousAt R 0 := continuousAt_const.add
    (E.continuous.continuousAt.comp (continuousAt_id.prodMk (hs.max ht)))
  have hRt : Tendsto R (𝓝 0) (𝓝 x) := hR0 ▸ hRc.tendsto
  have hfD : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m:=1) (by decide)
  have hgD : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (m:=1) (by decide)
  have hFe : ContinuousAt (fun y => fderiv ℝ f y e) x :=
    (hfD.clm_apply contDiffAt_const).continuousAt
  have hGe : ContinuousAt (fun y => fderiv ℝ g y e) x :=
    (hgD.clm_apply contDiffAt_const).continuousAt
  obtain ⟨W,hSub,hWo,hWx⟩ := _root_.mem_nhds_iff.mp hSign
  have hW : ∀ᶠ y in 𝓝 (0:LabelPlane), R y ∈ W := hRt (hWo.mem_nhds hWx)
  have hFd := hRt.eventually (hf.eventually (by decide))
  have hGd := hRt.eventually (hg.eventually (by decide))
  filter_upwards [hFd,hGd,hRt.eventually (hFe (Ioi_mem_nhds hF)),
    hRt.eventually (hGe (Ioi_mem_nhds hG)),hW] with y hyF hyG hF' hG' hyW
  have hW' : ∀ᶠ q in 𝓝 (R y), q ∈ W := hWo.mem_nhds hyW
  exact ⟨hyF.differentiableAt (by simp),hyG.differentiableAt (by simp),hF',hG',
    hW'.mono (fun _ h => hSub h)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_positive_axis_and_signed_side_persist_at_close_roots
