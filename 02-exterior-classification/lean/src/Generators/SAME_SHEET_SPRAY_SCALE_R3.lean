import TOD6_HORIZON_GENERATOR_SAME_SHEET_INTRINSIC_SPRAY_SMOOTH_R2
import GEODESIC_ACTUAL_AFFINE_TIME_SCALE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

def horizonIntrinsicStateScale (a : ℝ) :
    (SpaceModel × SpaceModel) →L[ℝ] (SpaceModel × SpaceModel) :=
  (ContinuousLinearMap.fst ℝ SpaceModel SpaceModel).prod
    (a • ContinuousLinearMap.snd ℝ SpaceModel SpaceModel)

theorem horizon_intrinsic_state_scale_apply (a : ℝ) (x : SpaceModel × SpaceModel) :
    horizonIntrinsicStateScale a x = (x.1,a • x.2) := rfl

theorem horizon_original_intrinsic_spray_scale
    (G : Cov2) (b : SpaceModel → ℝ) (q : SpaceModel × SpaceModel) (a : ℝ) :
    horizonActualProjectedGraphSpray G b (horizonIntrinsicStateScale a q) =
      horizonIntrinsicStateScale a (a • horizonActualProjectedGraphSpray G b q) := by
  let X := fun y : SpaceModel => fluxBoxFrame 1 (by norm_num) (b y,y)
  let u := (X q.1,fderiv ℝ X q.1 q.2)
  have hh : (geodesicField G (X q.1,fderiv ℝ X q.1 (a • q.2))).2 =
      a • a • (geodesicField G u).2 := by
    rw [map_smul]
    have h := congrArg Prod.snd (geodesicField_stateScale G a u)
    change (geodesicField G (geodesicStateScale a u)).2 = (a • (geodesicStateScale a (geodesicField G u))).2 at h
    exact h
  change ((a • q.2),nullAreaGraphProjection
    ((geodesicField G (X q.1,fderiv ℝ X q.1 (a • q.2))).2 -
      fderiv ℝ (fderiv ℝ X) q.1 (a • q.2) (a • q.2))) = _
  rw [hh]
  rw [horizon_intrinsic_state_scale_apply]
  apply Prod.ext
  · rfl
  · change nullAreaGraphProjection (a • a • (geodesicField G u).2 -
      fderiv ℝ (fderiv ℝ X) q.1 (a • q.2) (a • q.2)) =
        a • a • nullAreaGraphProjection ((geodesicField G u).2 -
          fderiv ℝ (fderiv ℝ X) q.1 q.2 q.2)
    simp only [map_smul,smul_apply,← smul_sub]

theorem horizon_original_intrinsic_spray_rescaled_arc
    (G : Cov2) (b : SpaceModel → ℝ) (q : ℝ → SpaceModel × SpaceModel) (a t : ℝ)
    (h : HasDerivAt q (horizonActualProjectedGraphSpray G b (q (a*t))) (a*t)) :
    HasDerivAt (fun u => horizonIntrinsicStateScale a (q (a*u)))
      (horizonActualProjectedGraphSpray G b (horizonIntrinsicStateScale a (q (a*t)))) t := by
  have ha : HasDerivAt (fun u : ℝ => a*u) a t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul a
  have hq := (horizonIntrinsicStateScale a).hasFDerivAt.comp_hasDerivAt t (h.scomp t ha)
  rwa [horizon_original_intrinsic_spray_scale]

end
end EMClassification
#print axioms EMClassification.horizon_original_intrinsic_spray_scale
#print axioms EMClassification.horizon_original_intrinsic_spray_rescaled_arc