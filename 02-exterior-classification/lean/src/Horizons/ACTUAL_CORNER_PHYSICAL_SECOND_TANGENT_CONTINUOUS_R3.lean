import TOD6_HORIZON_ACTUAL_CORNER_GAMMA_LOCAL_SMOOTH_EXTENSION_R2
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE
import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_HESSIAN_PASS_TO_LIP

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

/-- Continuity of the exact physical conormal applied to the very
same second fundamental expression. The local Christoffel value is
read at the actual graph point throughout. -/
theorem original_corner_continuous_physical_second_tangent_residual
    (G : Cov2) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel)
    (z : SpaceTimeModel) (b : SpaceModel → ℝ) (x u v : SpaceModel)
    (hb : ContDiffAt ℝ ∞ b x)
    (hΓ : ContinuousAt (chartGamma G) (z+L (b x,x))) :
    let X := fun y => z+L (b y,y)
    ContinuousAt (fun y => originalCornerAmbientConormal L (fderiv ℝ b y)
      (immersionSecond G X y u v)) x := by
  dsimp only
  let X := fun y => z+L (b y,y)
  have hX : ContDiffAt ℝ ∞ X x :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp x (hb.prodMk contDiffAt_id))
  have hX₂ : ContDiffAt ℝ ((0+1)+1) X x := hX.of_le (by simp)
  have hX₁ := hX₂.fderiv_right_succ
  have hX₀ := hX₁.fderiv_right_succ
  have hu : ContinuousAt (fun y => fderiv ℝ X y u) x :=
    hX₁.continuousAt.clm_apply continuousAt_const
  have hv : ContinuousAt (fun y => fderiv ℝ X y v) x :=
    hX₁.continuousAt.clm_apply continuousAt_const
  have h2 : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ X) y u v) x :=
    (hX₀.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  change ContinuousAt (chartGamma G) (X x) at hΓ
  have hΓ' : ContinuousAt (fun y => chartGamma G (X y)) x := hΓ.tendsto.comp hX.continuousAt.tendsto
  have hS : ContinuousAt (fun y => immersionSecond G X y u v) x := by
    have he : (fun y => immersionSecond G X y u v) = fun y =>
        fderiv ℝ (fderiv ℝ X) y u v+chartGamma G (X y) (fderiv ℝ X y u) (fderiv ℝ X y v) := by
      funext y
      rw [immersionSecond_apply]
    rw [he]
    exact h2.add ((hΓ'.clm_apply hu).clm_apply hv)
  have hD : ContinuousAt (fderiv ℝ b) x :=
    ((hb.of_le (by simp : (0+1:WithTop ENat) ≤ ∞)).fderiv_right_succ).continuousAt
  exact (((original_corner_ambient_conormal_as_continuous_affine L).continuousAt).comp hD).clm_apply hS

end
end EMClassification
#print axioms EMClassification.original_corner_continuous_physical_second_tangent_residual
