import integration_tod3.RestActualOriginalHarmonicSpatialMaps
import integration_tod3.RecoveryActualOriginalOuterSphereFixesOrientation

/-! The Cartesian argument of the developing map is the solved harmonic
label, not the original selected-end coordinate.  A large constant boost
can move raw points by more than their radius.  The true rank-one rest
frame has a positive radial component, which is enough even for the full
nonzero shift and the original global Lipschitz harmonic correction. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function RestHarmonic
open scoped Topology ContDiff NNReal InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_recovery_acute_vector_sum_does_not_shrink (x v : SpaceModel)
    (h : 0≤ inner ℝ x v) : ‖x‖≤‖x+v‖ := by
  by_cases p : 0<‖x‖
  · have a := (le_abs_self _).trans (abs_real_inner_le_norm x (x+v))
    rw [inner_add_right,real_inner_self_eq_norm_sq] at a
    exact (mul_le_mul_iff_right₀ p).mp (by nlinarith only [h,a])
  · exact (le_of_not_gt p).trans (norm_nonneg _)

theorem actual_recovery_true_rest_frame_chord_controls_two_radii
    (m x : SpaceModel) (s : unitInterval) :
    let A := normOriginalRestSpatialFrame m
    ‖x‖≤‖x+(s:ℝ) • (A x-x)‖ ∧ (s:ℝ)*‖A x‖≤‖x+(s:ℝ) • (A x-x)‖ := by
  intro A
  let c := (normOriginalRestRankLength m+1)⁻¹
  have cp : 0≤c := inv_nonneg.mpr (by linarith only [(norm_original_rest_rank_length_pos_square m).1])
  have eq : A x=x+c • (inner ℝ m x • m) := rfl
  have H : 0≤ inner ℝ x (A x-x) := by
    rw [eq,add_sub_cancel_left,real_inner_smul_right,real_inner_smul_right,real_inner_comm x m]
    exact mul_nonneg cp (mul_self_nonneg _)
  have non : 0≤ inner ℝ x (A x) := by
    have q := real_inner_self_nonneg (x:=x)
    rw [inner_sub_right] at H
    linarith
  refine ⟨actual_recovery_acute_vector_sum_does_not_shrink x _ (by rw [real_inner_smul_right]; exact mul_nonneg s.property.1 H),?_⟩
  have pp : 0≤ inner ℝ ((s:ℝ) • A x) ((1-(s:ℝ)) • x) := by
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (A x)]
    exact mul_nonneg s.property.1 (mul_nonneg (sub_nonneg.mpr s.property.2) non)
  have a := actual_recovery_acute_vector_sum_does_not_shrink _ _ pp
  rw [norm_smul,Real.norm_of_nonneg s.property.1] at a
  exact a.trans_eq (congrArg norm (by module))

theorem actual_recovery_lipschitz_correction_has_same_origin_price
    (D : SpaceModel→SpaceModel) (p : ℝ≥0) (L : LipschitzWith p D) (z : SpaceModel) :
    ‖D z‖≤(p:ℝ)*‖z‖+‖D 0‖ := by
  have kd := L.dist_le_mul z 0
  rw [dist_eq_norm,dist_zero_right] at kd
  have H := norm_add_le (D z-D 0) (D 0)
  rw [sub_add_cancel] at H
  linarith

theorem actual_recovery_solved_harmonic_forward_coercive_on_original_radius
    (m : SpaceModel) (u : Ix4→SpaceModel→ℝ) (p : ℝ≥0) (p1 : p<1)
    (L : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u)) (x : SpaceModel) :
    (1-(p:ℝ))*‖x‖-‖normOriginalRestHarmonicSpatialDisplacement u 0‖≤
      ‖restMassActualHarmonicSpatialForwardFromRaw m u x‖ := by
  let A := normOriginalRestSpatialFrame m
  let D := normOriginalRestHarmonicSpatialDisplacement u
  have ax := (actual_recovery_true_rest_frame_chord_controls_two_radii m x 1).1
  change ‖x‖≤‖x+(1:ℝ) • (A x-x)‖ at ax
  rw [one_smul,add_sub_cancel] at ax
  have c := actual_recovery_lipschitz_correction_has_same_origin_price D p L (A x)
  have n := norm_sub_le (A x+D (A x)) (D (A x))
  rw [add_sub_cancel_right] at n
  have pos : 0≤1-(p:ℝ) := sub_nonneg.mpr (show (p:ℝ)≤1 from p1.le)
  have cmp := mul_le_mul_of_nonneg_left ax pos
  change _≤‖A x+D (A x)‖
  linarith only [c,n,cmp]

theorem actual_recovery_original_rest_harmonic_developing_protected_chord
    (m : SpaceModel) (u : Ix4→SpaceModel→ℝ) (p : ℝ≥0) (p1 : p<1)
    (L : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    (Y : SpaceModel→SpaceModel) (R M : ℝ) (m0 : 0≤M)
    (E : ∀ z,R≤‖z‖→‖Y z-z‖≤M)
    (x : SpaceModel) (large : R≤(1-(p:ℝ))*‖x‖-‖normOriginalRestHarmonicSpatialDisplacement u 0‖)
    (s : unitInterval) :
    let A := normOriginalRestSpatialFrame m
    let d := ‖normOriginalRestHarmonicSpatialDisplacement u 0‖+M
    let W := Y ∘ restMassActualHarmonicSpatialForwardFromRaw m u
    (1-(p:ℝ))*‖x‖-d≤‖x+(s:ℝ) • (W x-x)‖ ∧
      ‖x+(s:ℝ) • (W x-x)‖≤(2+((p:ℝ)+1)*‖A.toContinuousLinearMap‖)*‖x‖+d := by
  intro A d W
  let D := normOriginalRestHarmonicSpatialDisplacement u
  let G := restMassActualHarmonicSpatialForwardFromRaw m u
  let Z := x+(s:ℝ) • (A x-x)
  let Q := x+(s:ℝ) • (W x-x)
  have yd := E (G x) (large.trans (actual_recovery_solved_harmonic_forward_coercive_on_original_radius m u p p1 L x))
  have wc : ‖W x-A x‖≤(p:ℝ)*‖A x‖+d := by
    have cut := norm_add_le (Y (G x)-G x) (D (A x))
    have eq : Y (G x)-G x+D (A x)=W x-A x := by change Y (G x)-(A x+D (A x))+D (A x)=Y (G x)-A x; abel
    rw [eq] at cut
    unfold d
    linarith only [yd,cut,actual_recovery_lipschitz_correction_has_same_origin_price D p L (A x)]
  obtain ⟨low,li⟩ := actual_recovery_true_rest_frame_chord_controls_two_radii m x s
  change ‖x‖≤‖Z‖ at low
  change (s:ℝ)*‖A x‖≤‖Z‖ at li
  have sd : 0≤d := add_nonneg (norm_nonneg _) m0
  have sE : ‖(s:ℝ) • (W x-A x)‖≤(p:ℝ)*‖Z‖+d := by
    rw [norm_smul,Real.norm_of_nonneg s.property.1]
    have k := mul_le_mul_of_nonneg_left wc s.property.1
    have l := mul_le_mul_of_nonneg_left li p.coe_nonneg
    have b := mul_le_mul_of_nonneg_right s.property.2 sd
    nlinarith only [k,l,b]
  have qz : Q-(s:ℝ) • (W x-A x)=Z := by unfold Q Z; module
  have kl := norm_sub_le Q ((s:ℝ) • (W x-A x))
  rw [qz] at kl
  have c0 : 0≤1-(p:ℝ) := sub_nonneg.mpr (show (p:ℝ)≤1 from p1.le)
  have h₁ := mul_le_mul_of_nonneg_left low c0
  have ua : ‖A x‖≤‖A.toContinuousLinearMap‖*‖x‖ := A.toContinuousLinearMap.le_opNorm x
  have ww : W x-x=(W x-A x)+(A x-x) := by abel
  have u₁ := norm_add_le (W x-A x) (A x-x)
  rw [←ww] at u₁
  have u₂ := norm_sub_le (A x) x
  have u₃ := norm_add_le x ((s:ℝ) • (W x-x))
  rw [norm_smul,Real.norm_of_nonneg s.property.1] at u₃
  have u₄ := mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg (W x-x))
  have u₅ := mul_le_mul_of_nonneg_left ua (add_nonneg p.coe_nonneg zero_le_one)
  change _≤‖Q‖ ∧ ‖Q‖≤_
  refine ⟨by linarith only [h₁,kl,sE],?_⟩
  change ‖x+(s:ℝ) • (W x-x)‖≤_
  linarith only [wc,u₁,u₂,u₃,u₄,u₅]

#print axioms actual_recovery_true_rest_frame_chord_controls_two_radii
#print axioms actual_recovery_solved_harmonic_forward_coercive_on_original_radius
#print axioms actual_recovery_original_rest_harmonic_developing_protected_chord
end
end EMClassification.Tod3.Recovery
