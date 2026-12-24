import TOD2_REALIZATION_KN_ACTUAL_SMOOTH_HORIZON_CUT_AND_OPPOSITE_ESCAPE_R4
import TOD2_REALIZATION_MP_ACTUAL_OPPOSITE_COLLAR_SEPARATION_R3

/-! The very same original MP time receives a radial primitive.
It is identically unchanged outside the compact transition;
at the root it has a finite affine trace in the genuine ingoing
coordinate. This is an integrated cutoff, not a product of a cutoff
with the diverging time shift. -/
namespace EMClassification.MPCenters
open Set Function Filter Metric KNConverse ConverseCut
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {k:ℕ}

def mpActualOriginalCutRadialBump (ρ:ℝ) (h:0<ρ) : ContDiffBump (0:ℝ) where
  rIn:=ρ
  rOut:=2*ρ
  rIn_pos:=h
  rIn_lt_rOut:=by linarith only [h]

theorem mp_actual_original_cut_bump_has_exact_inner_outer_plateaux (ρ:ℝ) (h:0<ρ) :
    let χ:ℝ→ℝ:=mpActualOriginalCutRadialBump ρ h
    ContDiff ℝ ∞ χ∧(∀r,0≤χ r∧χ r≤1)∧
      (∀r∈Ioo (0:ℝ) ρ,χ r=1)∧(∀r≥2*ρ,χ r=0) := by
  intro χ
  let b:=mpActualOriginalCutRadialBump ρ h
  refine ⟨b.contDiff,fun _=>⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro r R
    apply b.one_of_mem_closedBall
    change dist r 0≤ρ
    rw [Real.dist_eq,sub_zero,abs_of_pos R.1]
    exact R.2.le
  · intro r R
    by_contra! H
    have S : r∈Function.support (b:ℝ→ℝ):=H
    rw [b.support_eq] at S
    have L : dist r 0<2*ρ:=Metric.mem_ball.mp S
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith only [R,h])] at L
    linarith only [R,L]

def mpActualOriginalCutTimeCorrection (P:MPCenters k) (i:Fin k) (C ρ:ℝ) (h:0<ρ) : ℝ→ℝ :=
  actualOuterNormalizedRadialCorrection (mpActualOriginalCutRadialBump ρ h)
    (fun r=> (P.mass i/r+P.actualMPRegularBase i)^2-C) (2*ρ)

theorem mp_actual_original_cut_clock_compact_transition_and_exact_finite_root
    (P:MPCenters k) (i:Fin k) (C ρ τ₀:ℝ) (h:0<ρ) :
    let χ:=mpActualOriginalCutRadialBump ρ h
    let W:=P.mpActualOriginalCutTimeCorrection i C ρ h
    ContDiffOn ℝ ∞ W (Ioi 0) ∧
    (∀r>0,HasDerivAt W (χ r*((P.mass i/r+P.actualMPRegularBase i)^2-C)) r) ∧
    (∀r≥2*ρ,W r=0) ∧
    ∃c:ℝ,∀r∈Ioo (0:ℝ) ρ,∀τ:ℝ,τ+W r=τ₀→
      τ+mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i) r=c+C*r := by
  intro χ W
  let q:=fun r:ℝ=>(P.mass i/r+P.actualMPRegularBase i)^2-C
  obtain ⟨Cs,_,In,Out⟩:=mp_actual_original_cut_bump_has_exact_inner_outer_plateaux ρ h
  have qC : ContDiffOn ℝ ∞ q (Ioi 0) :=
    (((contDiffOn_const.div contDiffOn_id (fun r (R:r∈Ioi (0:ℝ))=>(show 0<r from R).ne')).add contDiffOn_const).pow 2).sub contDiffOn_const
  have xd (r:ℝ) (R:0<r):HasDerivAt W (χ r*q r) r:=
    original_cut_actual_radial_primitive_derivative χ q 0 (2*ρ) r (by linarith only [h]) R
      (Cs.continuous.continuousOn.mul qC.continuousOn)
  refine ⟨kn_actual_radial_smooth_primitive_from_its_exact_derivative (Ioi 0) isOpen_Ioi W
    (fun r=>χ r*q r) (Cs.contDiffOn.mul qC) (fun r R=>xd r R),xd,?_,?_⟩
  · intro r R
    have z : W (2*ρ)=0:=intervalIntegral.integral_same
    have d (r:ℝ) (H:r∈Ici (2*ρ)):HasDerivAt W 0 r := by
      have K := xd r (by linarith only [show 2*ρ≤r from H,h])
      rw [Out r H,zero_mul] at K
      exact K
    have M:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=W) (C:=0)
      (fun r H=>(d r H).differentiableAt) (fun r H=>by rw [(d r H).deriv,norm_zero])
      (convex_Ici (2*ρ)) (show 2*ρ∈Ici (2*ρ) from show 2*ρ≤2*ρ from le_rfl) R
    rw [z,sub_zero,zero_mul] at M
    exact norm_eq_zero.mp (le_antisymm M (norm_nonneg _))
  · have w (r:ℝ) (R:r∈Ioo (0:ℝ) (0+ρ)) :
        HasDerivAt (mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i)) (q r+C) r := by
      unfold q
      rw [sub_add_cancel]
      exact norm_MP_actual_shift_primitive_derivative _ _ r R.1
    obtain ⟨c,J⟩:=original_cut_plateau_has_exact_finite_signed_clock χ q
      (mpActualSignedShiftPrimitive (P.mass i) (P.actualMPRegularBase i)) 0 (2*ρ) ρ C τ₀
      (by linarith only [h]) h (Cs.continuous.continuousOn.mul qC.continuousOn)
      (fun r R=>In r (by simpa only [zero_add] using R)) w
    exact ⟨c,fun r R τ T=>by simpa only [zero_add,sub_zero] using J r (by simpa only [zero_add] using R) τ T⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_cut_bump_has_exact_inner_outer_plateaux
#print axioms EMClassification.MPCenters.mp_actual_original_cut_clock_compact_transition_and_exact_finite_root
