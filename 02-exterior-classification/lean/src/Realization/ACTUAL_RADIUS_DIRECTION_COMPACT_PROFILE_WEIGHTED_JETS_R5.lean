import TOD2_REALIZATION_ACTUAL_COMPACT_PROFILE_WEIGHTED_COMPOSITION_ALL_JETS_R4
import TOD2_REALIZATION_ACTUAL_WEIGHTED_MULTIPLICATIVE_JETS_IN_TRUE_FAR_ROOM

/-! Apply a compact regular profile to the one actual inverse radius
and normalized ordinary Euclidean direction. Wide radial bounds
convert the inverse radius weight into true ordinary jets. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def originalActualRadiusDirection (x:SpaceModel):ℝ×SpaceModel :=
  (‖x‖⁻¹,originalActualEuclideanDirection x)

theorem original_actual_radius_direction_full_weighted_jets
    (R:ℝ) (R₀:1≤R) (n:ℕ) :
    ∃C>0,∀x:SpaceModel,R<‖x‖→
      ‖iteratedFDeriv ℝ n originalActualRadiusDirection x‖≤C/‖x‖^n := by
  obtain ⟨C,C0,A⟩:=actual_reciprocal_Euclidean_radius_all_derivatives_size n
  obtain ⟨D,D0,B⟩:=actual_euclidean_unit_direction_all_weighted_jets n
  refine ⟨C+D,add_pos C0 D0,?_⟩
  intro x X
  have X1 : 1<‖x‖:=R₀.trans_lt X
  have X0:0<‖x‖:=zero_lt_one.trans X1
  have Ne:x≠0:=norm_pos_iff.mp X0
  have q : ContDiffAt ℝ n (fun y:SpaceModel=>‖y‖⁻¹) x:=
    (contDiffAt_norm ℝ Ne).inv X0.ne'
  have u : ContDiffAt ℝ n originalActualEuclideanDirection x :=
    (actual_euclidean_unit_direction_smooth_on_punctured_space.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds Ne)).of_le (by simp)
  unfold originalActualRadiusDirection
  rw [iteratedFDeriv_prodMk q u le_rfl]
  let Mf:=iteratedFDeriv ℝ n (fun y:SpaceModel=>‖y‖⁻¹) x
  let Mg:=iteratedFDeriv ℝ n originalActualEuclideanDirection x
  have c : ‖Mf‖≤C/‖x‖^n:=(A x Ne).trans
    (div_le_div_of_nonneg_left C0.le (pow_pos X0 _) (pow_le_pow_right₀ X1.le (Nat.le_succ n)))
  have d : ‖Mg‖≤D/‖x‖^n:=B x Ne
  have P0 : 0≤(C+D)/‖x‖^n:=div_nonneg (add_nonneg C0.le D0.le) (pow_nonneg X0.le _)
  exact ContinuousMultilinearMap.opNorm_le_bound P0 (fun z=>by
    change ‖(Mf z,Mg z)‖≤((C+D)/‖x‖^n)*∏i,‖z i‖
    rw [Prod.norm_def]
    apply max_le
    · exact (Mf.le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (c.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right D0.le) (pow_nonneg X0.le _)))
        (Finset.prod_nonneg (fun i _=>norm_nonneg (z i))))
    · exact (Mg.le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (d.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left C0.le) (pow_nonneg X0.le _)))
        (Finset.prod_nonneg (fun i _=>norm_nonneg (z i)))))

theorem original_actual_compact_radius_direction_profile_all_jets
    (R η:ℝ) (R₀:1≤R) (η₀:0<η) (Hη:η⁻¹≤R)
    (v:(ℝ×SpaceModel)→ℝ) (U:Set (ℝ×SpaceModel)) (Uo:IsOpen U)
    (H:(Icc (0:ℝ) η).prod (Metric.sphere (0:SpaceModel) 1)⊆U)
    (V:ContDiffOn ℝ ∞ v U) :
    ∀n:ℕ,∃C>0,∀x:SpaceModel,R<‖x‖→
      ‖iteratedFDeriv ℝ n (v∘originalActualRadiusDirection) x‖≤C/‖x‖^n := by
  let K:=(Icc (0:ℝ) η).prod (Metric.sphere (0:SpaceModel) 1)
  have KC : IsCompact K:=isCompact_Icc.prod (isCompact_sphere _ _)
  have KM : MapsTo originalActualRadiusDirection {x|R<‖x‖} K:=by
    intro x X
    have r:0<‖x‖:=zero_lt_one.trans (R₀.trans_lt X)
    have A : ‖x‖⁻¹≤η := by
      rw [show η=(η⁻¹)⁻¹ from (inv_inv η).symm]
      exact (inv_le_inv₀ r (inv_pos.mpr η₀)).mpr (Hη.trans X.le)
    have B : ‖originalActualEuclideanDirection x‖=1:=by
      change ‖‖x‖⁻¹ • x‖=1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r),inv_mul_cancel₀ r.ne']
    exact ⟨⟨(inv_pos.mpr r).le,A⟩,by
      change dist (originalActualEuclideanDirection x) 0=1
      rw [dist_zero_right,B]⟩
  have W : ContDiffOn ℝ ∞ originalActualRadiusDirection {x|R<‖x‖} := by
    intro x X
    have r:0<‖x‖:=zero_lt_one.trans (R₀.trans_lt X)
    have h₀ : ContDiffAt ℝ ∞ (fun y:SpaceModel=>‖y‖⁻¹) x:=(contDiffAt_norm ℝ (norm_pos_iff.mp r)).inv r.ne'
    apply h₀.contDiffWithinAt.prodMk
    exact actual_euclidean_unit_direction_smooth_on_punctured_space x (norm_pos_iff.mp r) |>.mono
      (fun y Y=>norm_pos_iff.mp (zero_lt_one.trans (R₀.trans_lt Y)))
  exact original_actual_compact_profile_has_all_radius_weighted_jets R R₀ originalActualRadiusDirection
    v U K Uo KC H V W KM (original_actual_radius_direction_full_weighted_jets R R₀)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_radius_direction_full_weighted_jets
#print axioms EMClassification.ConverseGlue.original_actual_compact_radius_direction_profile_all_jets
