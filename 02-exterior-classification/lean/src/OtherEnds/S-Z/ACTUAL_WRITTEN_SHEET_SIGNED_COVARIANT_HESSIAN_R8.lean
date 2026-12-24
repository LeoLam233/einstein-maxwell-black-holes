import TOD6_OTHER_END_ACTUAL_TG_SAME_SIGNED_TANGENT_HESSIAN_R5
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_TG_AT_LIP_CENTER_R4
import TOD6_HORIZON_ACTUAL_ORDINARY_OWN_SMOOTH_SIGNED_BOUNDARY_R5

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

/-- The physical graph uses exactly the height whose signed ambient
function is being differentiated; second jets are evaluated at
the actual common center. -/
theorem other_end_actual_same_written_sheet_signed_covariant_hessian
    (G : Cov2) (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (c : SpaceModel → ℝ) (hc0 : c 0 = 0) (hc : ContDiffAt ℝ ∞ c 0)
    (sgn : ℝ) (u v : SpaceModel)
    (hTG : originalCornerAmbientConormal L (fderiv ℝ c 0)
      (immersionSecond G (fun y => z+L (c y,y)) 0 u v) = 0) :
    let J := fun y => z+L (c y,y)
    let f := fun q : SpaceTimeModel => sgn*((L.symm (q-z)).1-c (L.symm (q-z)).2)
    let A := fderiv ℝ J 0
    fderiv ℝ (fderiv ℝ f) z (A u) (A v) = fderiv ℝ f z (chartGamma G z (A u) (A v)) := by
  intro J f A
  let T := fun q : SpaceTimeModel => L.symm (q-z)
  have hT : ContDiff ℝ ∞ T := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have ht0 : T z = 0 := by simp [T]
  have hC' : ContDiffAt ℝ ∞ c (T z).2 := by simpa only [ht0,Prod.snd_zero] using hc
  have hf0 : ContDiffAt ℝ ∞ (fun q : SpaceTimeModel => (T q).1-c (T q).2) z :=
    hT.fst.contDiffAt.sub (hC'.comp z hT.snd.contDiffAt)
  have hsConst : ContDiffAt ℝ ∞ (fun _ : SpaceTimeModel => sgn) z := contDiffAt_const
  have hf : ContDiffAt ℝ ∞ f z := hsConst.mul hf0
  have hzConst : ContDiffAt ℝ ∞ (fun _ : SpaceModel => z) 0 := contDiffAt_const
  have hJ : ContDiffAt ℝ ∞ J 0 :=
    hzConst.add (L.contDiff.contDiffAt.comp 0 (hc.prodMk contDiffAt_id))
  have hJ0 : J 0 = z := by simp [J,hc0]
  have hGerm : (f ∘ J) = fun _ => 0 := by
    funext y
    simp [f,J]
  have hRaw := (original_corner_written_height_inequalities_exact_ambient_conormals L z z c
    (hC'.differentiableAt (by simp))).1
  have hDer (d : SpaceTimeModel) : fderiv ℝ f z d =
      sgn*originalCornerAmbientConormal L (fderiv ℝ c 0) d := by
    have hF := hRaw.const_mul sgn
    have hFE := hF.fderiv
    change fderiv ℝ f z = _ at hFE
    rw [hFE]
    simp
  have hTc : fderiv ℝ f z (immersionSecond G J 0 u v) = 0 := by
    rw [hDer,hTG,mul_zero]
  have hΓ : fderiv ℝ f (J 0) (fderiv ℝ (fderiv ℝ J) 0 u v+
      chartGamma G z (A u) (A v)) = 0 := by
    rw [hJ0]
    simpa only [immersionSecond_apply,hJ0] using hTc
  have hs := other_end_actual_totally_geodesic_sheet_signed_tangent_hessian J f 0 u v
    (chartGamma G z (A u) (A v)) (hJ.of_le (by simp)) ((hJ0.symm ▸ hf).of_le (by simp))
    (Filter.EventuallyEq.of_eq hGerm) hΓ
  simpa only [hJ0] using hs

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_written_sheet_signed_covariant_hessian