import TOD6_OTHER_END_ACTUAL_WRITTEN_SHEET_SIGNED_COVARIANT_HESSIAN_R8
import TOD6_OTHER_END_ACTUAL_ONE_WRITTEN_SHEET_TANGENT_KERNEL_EXACT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- Any two ambient vectors annihilated by the actual continued
sheet's conormal have the true signed ambient Hessian law, not
merely the frame-axis vectors used to describe the sheet. -/
theorem other_end_actual_same_written_sheet_signed_hessian_on_entire_kernel
    (G : Cov2) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (c : SpaceModel → ℝ) (hc0 : c 0 = 0) (hc : ContDiffAt ℝ ∞ c 0) (sgn : ℝ)
    (hTG : ∀ u v : SpaceModel, originalCornerAmbientConormal L (fderiv ℝ c 0)
      (immersionSecond G (fun y => z+L (c y,y)) 0 u v) = 0) :
    let f := fun q : SpaceTimeModel => sgn*((L.symm (q-z)).1-c (L.symm (q-z)).2)
    ∀ u v : SpaceTimeModel,
      originalCornerAmbientConormal L (fderiv ℝ c 0) u = 0 →
      originalCornerAmbientConormal L (fderiv ℝ c 0) v = 0 →
      fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (chartGamma G z u v) := by
  intro f u v hu hv
  obtain ⟨a,ha⟩ := (other_end_actual_one_written_sheet_tangent_kernel_exact L z c 0
    (hc.differentiableAt (by simp)) u).mp hu
  obtain ⟨b,hb⟩ := (other_end_actual_one_written_sheet_tangent_kernel_exact L z c 0
    (hc.differentiableAt (by simp)) v).mp hv
  rw [←ha,←hb]
  exact other_end_actual_same_written_sheet_signed_covariant_hessian G L z c hc0 hc sgn a b (hTG a b)

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_written_sheet_signed_hessian_on_entire_kernel