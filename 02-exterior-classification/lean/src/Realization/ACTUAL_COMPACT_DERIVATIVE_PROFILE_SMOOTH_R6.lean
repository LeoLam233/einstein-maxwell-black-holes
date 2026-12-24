
import TOD2_REALIZATION_ACTUAL_COMPACT_WEIGHT_SPATIAL_DERIVATIVE_PROFILE_R7

/-! The actual compact-gradient coefficient retains full smoothness
in the same sphere room, with the true tangent profiles. -/
namespace EMClassification.ConverseGlue
open Set Function Filter
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

theorem original_actual_reciprocal_radius_smooth_away_from_zero :
    ContDiffOn ℝ ∞ actualReciprocalRadius ({0}ᶜ:Set SpaceModel) := by
  intro n N
  exact ((contDiffAt_norm ℝ (show n≠0 from N)).inv
    (norm_pos_iff.mpr (show n≠0 from N)).ne').contDiffWithinAt

theorem actual_compact_differentiated_profile_is_smooth
    (W:Set (ℝ×SpaceModel)) (O:IsOpen W) (N:∀z∈W,z.2≠0)
    (F:(ℝ×SpaceModel)→ℝ) (S:ContDiffOn ℝ ∞ F W) (m:ℕ) (v:SpaceModel) :
    ContDiffOn ℝ ∞ (actualCompactDifferentiatedProfile F m v) W := by
  intro z Z
  let W₀:Set SpaceModel:=({0}ᶜ:Set SpaceModel)
  have OO:IsOpen W₀:=isClosed_singleton.isOpen_compl
  have Y:z.2∈W₀:=N z Z
  have sF : ContDiffAt ℝ ∞ F z:=S.contDiffAt (O.mem_nhds Z)
  have K : ContDiffAt ℝ ∞ (fderiv ℝ F) z:=sF.fderiv_right (m:=∞) (by simp)
  have Q : ContDiffAt ℝ ∞ (fderiv ℝ actualReciprocalRadius) z.2:=
    (original_actual_reciprocal_radius_smooth_away_from_zero.contDiffAt (OO.mem_nhds Y)).fderiv_right (m:=∞) (by simp)
  have T : ContDiffAt ℝ ∞ (fderiv ℝ originalActualEuclideanDirection) z.2:=
    (actual_euclidean_unit_direction_smooth_on_punctured_space.contDiffAt (OO.mem_nhds Y)).fderiv_right (m:=∞) (by simp)
  have P : ContDiffAt ℝ ∞ (fun x:ℝ×SpaceModel=>fderiv ℝ actualReciprocalRadius x.2 v) z:=
    (Q.comp z contDiff_snd.contDiffAt).clm_apply contDiffAt_const
  have R : ContDiffAt ℝ ∞ (fun x:ℝ×SpaceModel=>fderiv ℝ originalActualEuclideanDirection x.2 v) z:=
    (T.comp z contDiff_snd.contDiffAt).clm_apply contDiffAt_const
  have A : ContDiffAt ℝ ∞ (fun x:ℝ×SpaceModel=>x.1*fderiv ℝ actualReciprocalRadius x.2 v) z:=
    contDiff_fst.contDiffAt.mul P
  exact (((contDiffAt_const.mul P).mul sF).add (K.clm_apply (A.prodMk R))).contDiffWithinAt

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_compact_differentiated_profile_is_smooth
