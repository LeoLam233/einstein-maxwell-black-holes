
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_SAME_AFFINE_CUT_SECOND_FORM_R10
import TOD2_REALIZATION_ACTUAL_WEIGHTED_NATIVE_JETS_TO_ORIGINAL_AFFALLOFF_R2

/-! Exact AF exponents of both forms of the same KN hypersurface,
with all directions on one original Cartesian end and full real jets. -/
namespace EMClassification.KNConverse
open Set Function Filter Matrix Metric ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2440000

def knActualCompactPuncturedADMRoom (P:Parameters) : Set (ℝ×SpaceModel) :=
  knActualCompactADMRoom P ∩ {z|z.2≠0}

theorem kn_actual_same_compact_cut_K_profile_smooth (P:Parameters) (i j:Ix3) :
    ContDiffOn ℝ ∞ (knActualCompactCutSecondProfile P i j) (knActualCompactPuncturedADMRoom P) := by
  let W:=knActualCompactPuncturedADMRoom P
  let U:=knActualFarProfileRoom P
  obtain ⟨_,O,I,_⟩:=kn_actual_same_compact_ADM_room_inverse_functions P
  have Oo:IsOpen W:=O.inter (isClosed_singleton.isOpen_compl.preimage continuous_snd)
  have N (z:ℝ×SpaceModel) (Z:z∈W):z.2≠0:=Z.2
  have WW:W⊆knActualCompactADMRoom P:=inter_subset_left
  have U₀:W⊆U:=WW.trans (inter_subset_left.trans inter_subset_left)
  have H (a b:Ix3):ContDiffOn ℝ ∞ (knActualCompactSpaceRowProfile P a b) W:=
    ((kn_actual_same_cartesian_compact_profiles_are_smooth P a b).1).mono U₀
  have B (a:Ix3):ContDiffOn ℝ ∞ (knActualCompactMixedRowProfile P a) W:=
    ((kn_actual_same_cartesian_compact_profiles_are_smooth P a a).2).mono U₀
  have H₁ (a b k:Ix3):ContDiffOn ℝ ∞ (knActualCompactSpaceFirstJetProfile P a b k) W:=
    actual_compact_differentiated_profile_is_smooth W Oo N _ (H a b) 1 (endUnitAxis k)
  have B₁ (a k:Ix3):ContDiffOn ℝ ∞ (knActualCompactMixedFirstJetProfile P a k) W:=
    actual_compact_differentiated_profile_is_smooth W Oo N _ (B a) 2 (endUnitAxis k)
  have I₀:ContDiffOn ℝ ∞ (fun z=>((knActualCompactPhysicalMatrix P z)⁻¹) 0 0) W:=
    (I 0 0).mono (WW.trans inter_subset_left)
  have I₁ (k:Ix3):ContDiffOn ℝ ∞ (fun z=>knActualCompactMixedInverseProfile P z k) W:=
    ((kn_actual_same_compact_inverse_and_clock_coefficients_smooth P k).1).mono WW
  have K : ContDiffOn ℝ ∞ (fun z=>∑ k:Ix3,knActualCompactMixedInverseProfile P z k*
      (knActualCompactSpaceFirstJetProfile P k j i z+knActualCompactSpaceFirstJetProfile P k i j z-
        knActualCompactSpaceFirstJetProfile P i j k z)) W:=by
    apply ContDiffOn.sum (s:=Finset.univ)
    intro k _
    exact (I₁ k).mul (((H₁ k j i).add (H₁ k i j)).sub (H₁ i j k))
  have L := ((kn_actual_same_compact_inverse_and_clock_coefficients_smooth P 0).2).mono WW
  exact (L.mul ((I₀.mul ((B₁ j i).add (B₁ i j))).add (contDiff_fst.contDiffOn.mul K))).div_const 2

theorem kn_actual_same_written_affine_cut_has_true_h_K_AF
    (P:Parameters) (τ R₀:ℝ) :
    let G:=knActualCompactWrittenMetric P
    let b:=originalActualAffineCartesianTimeSlice τ
    let h:=fun x i j=>inducedCoord G b x i j
    let k:=fun x i j=>secondCoord G b (fun _=>originalActualInverseClockNormal (G (b x))) x i j
    ∃ R≥max 1 R₀,(∀x:SpaceModel,R<‖x‖ → originalActualRadiusDirection x∈knActualCompactADMRoom P)
      ∧ AFFalloff R 1 h k := by
  intro G b h k
  let W:=knActualCompactPuncturedADMRoom P
  obtain ⟨δ,δ₀,Gd⟩:=kn_actual_true_compact_ADM_room_contains_whole_far_sphere P
  let R:=max (max 1 R₀) δ⁻¹
  have R0:max 1 R₀≤R:=le_max_left _ _
  have R1:1≤R:=(le_max_left _ _).trans R0
  have Rδ:δ⁻¹≤R:=le_max_right _ _
  have Op:IsOpen W:=((kn_actual_same_compact_ADM_room_inverse_functions P).2.1).inter
    (isClosed_singleton.isOpen_compl.preimage continuous_snd)
  have Cw : (Icc (0:ℝ) δ ×ˢ sphere (0:SpaceModel) 1)⊆W:=by
    intro x X
    refine ⟨Gd X,?_⟩
    have V:dist x.2 0=1:=X.2
    intro D
    rw [D,dist_self] at V
    exact zero_ne_one V
  have Room (x:SpaceModel) (X:R<‖x‖):originalActualRadiusDirection x∈W:=by
    apply Cw
    have x₀:0<‖x‖:=zero_lt_one.trans (R1.trans_lt X)
    have P : ‖x‖⁻¹≤δ:=by
      rw [show δ=(δ⁻¹)⁻¹ from (inv_inv δ).symm]
      exact (inv_le_inv₀ x₀ (inv_pos.mpr δ₀)).mpr (Rδ.trans X.le)
    refine ⟨⟨(inv_pos.mpr x₀).le,P⟩,?_⟩
    change dist (‖x‖⁻¹ • x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr x₀),inv_mul_cancel₀ x₀.ne']
  have smooth_h (i j:Ix3) : ContDiffOn ℝ ∞ (knActualCompactSpaceRowProfile P i j) W:=
    ((kn_actual_same_cartesian_compact_profiles_are_smooth P i j).1).mono
      (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
  refine ⟨R,R0,fun x X=>(Room x X).1,one_pos,?_,?_⟩
  · intro i j
    let f:=fun x:SpaceModel=>(‖x‖⁻¹)^1*knActualCompactSpaceRowProfile P i j (originalActualRadiusDirection x)
    have E : DerivativeFalloff R (1:ℝ) 2 f:=by
      simpa only [Nat.cast_one] using (original_actual_derivative_falloff_from_same_integer_weighted_jets f R R1 1 1 2 le_rfl
        (fun m=>original_actual_compact_profile_times_radius_power_all_jets R δ R1 δ₀ Rδ
          (knActualCompactSpaceRowProfile P i j) W Op Cw (smooth_h i j) 1 m))
    apply original_actual_derivative_falloff_transfers_on_exact_same_open_tail _ f R 1 2 _ E
    intro x _
    have X : spatialOf (b x)=x:= (kn_actual_shifted_Cartesian_spatial_projection_is_published (b x)).symm.trans
      (kn_actual_cartesian_projection_of_same_axes τ x 0).2.2
    change inducedCoord G b x i j-_ = _
    rw [(original_actual_affine_Cartesian_cut_true_hessian_and_metric_rows G τ x i j).2]
    change (if i=j then (1:ℝ) else 0)+‖spatialOf (b x)‖⁻¹*
      knActualCompactSpaceRowProfile P i j (originalActualRadiusDirection (spatialOf (b x)))-
        (if i=j then 1 else 0)=f x
    rw [X]
    unfold f
    ring
  · intro i j
    let f:=fun x:SpaceModel=>(‖x‖⁻¹)^3*knActualCompactCutSecondProfile P i j (originalActualRadiusDirection x)
    have E : DerivativeFalloff R (2:ℝ) 1 f:=by
      simpa only [Nat.cast_ofNat] using (original_actual_derivative_falloff_from_same_integer_weighted_jets f R R1 3 2 1 (by decide)
        (fun m=>original_actual_compact_profile_times_radius_power_all_jets R δ R1 δ₀ Rδ
          (knActualCompactCutSecondProfile P i j) W Op Cw (kn_actual_same_compact_cut_K_profile_smooth P i j) 3 m))
    rw [show (1:ℝ)+1=2 by norm_num]
    apply original_actual_derivative_falloff_transfers_on_exact_same_open_tail _ f R 2 1 _ E
    intro x X
    exact kn_actual_same_affine_cut_second_form_exact_compact_profile P τ x
      (norm_pos_iff.mp (zero_lt_one.trans (R1.trans_lt X))) (Room x X).1 i j

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_compact_cut_K_profile_smooth
#print axioms EMClassification.KNConverse.kn_actual_same_written_affine_cut_has_true_h_K_AF
