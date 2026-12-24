import TOD6_HORIZON_GENERATOR_TRUE_AUXILIARY_NULL_SPEED_NORMALIZATION_R7

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The property of transporting unit auxiliary speed determines the
non-affine correction uniquely. This characterization will transport the
normalized vector field between two original charts without differentiating
a chosen auxiliary coordinate convention a second time. -/
theorem horizon_null_normalization_correction_unique
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear)
    (x v : ℝ → SpaceTimeModel) (t c : ℝ)
    (hSym : ∀ u w, A (x t) u w = A (x t) w u)
    (hA : DifferentiableAt ℝ A (x t)) (hPos : 0 < A (x t) (v t) (v t))
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (c • v t-chartGamma G (x t) (v t) (v t)) t)
    (hSpeed : HasDerivAt (fun s => A (x s) (v s) (v s)) 0 t) :
    c = horizonNullAuxiliarySpeedCorrection G A (x t) (v t) := by
  let F := A (x t)
  let u := v t
  let Γ := chartGamma G (x t) u u
  let d := fderiv ℝ A (x t) u u u
  let e := c • u-Γ
  let U := fderiv ℝ A (x t) u
  have hL : HasDerivAt (A ∘ x) U t :=
    HasFDerivAt.comp_hasDerivAt (l := A) (f := x) t hA.hasFDerivAt hx
  have hE : HasDerivAt v e t := hv
  have hI : HasDerivAt (fun s => A (x s) (v s)) (U u + F e) t := hL.clm_apply hE
  have hRaw : HasDerivAt (fun s => A (x s) (v s) (v s)) ((U u+F e) u+F u e) t :=
    hI.clm_apply hE
  have h : HasDerivAt (fun s => A (x s) (v s) (v s)) (d+F e u+F u e) t := by
    simpa only [add_apply,d,U] using hRaw
  have h0 := h.unique hSpeed
  rw [hSym u e] at h0
  simp only [e,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul] at h0
  have hM : c * F u u = F Γ u-d/2 := by linarith only [h0]
  exact (eq_div_iff hPos.ne').mpr hM

end
end EMClassification
#print axioms EMClassification.horizon_null_normalization_correction_unique
