import TOD2_REALIZATION_ACTUAL_RADIUS_DIRECTION_COMPACT_PROFILE_WEIGHTED_JETS_R5
import TOD2_REALIZATION_ACTUAL_WEIGHTED_MULTIPLICATIVE_JETS_IN_TRUE_FAR_ROOM

/-! Any true compact radial/angular profile times a fixed radial
power has all weighted derivatives on the original entire far end. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1470000

theorem original_actual_compact_profile_times_radius_power_all_jets
    (R η:ℝ) (R₀:1≤R) (η₀:0<η) (Hη:η⁻¹≤R)
    (v:(ℝ×SpaceModel)→ℝ) (U:Set (ℝ×SpaceModel)) (Uo:IsOpen U)
    (H:(Icc (0:ℝ) η).prod (sphere (0:SpaceModel) 1)⊆U)
    (V:ContDiffOn ℝ ∞ v U) (m n:ℕ) :
    ∃C>0,∀x:SpaceModel,R<‖x‖→
      ‖iteratedFDeriv ℝ n (fun y:SpaceModel=>(‖y‖⁻¹)^m*v (originalActualRadiusDirection y)) x‖≤
        C/‖x‖^(n+m) := by
  let D:Set SpaceModel:={x|R<‖x‖}
  let q:=fun x:SpaceModel=>‖x‖⁻¹
  let f:=v∘originalActualRadiusDirection
  have Do:IsOpen D:=isOpen_lt continuous_const continuous_norm
  have Rn : 0≤R:=zero_le_one.trans R₀
  have nz (x:SpaceModel) (X:x∈D) : x≠0:=norm_pos_iff.mp (Rn.trans_lt X)
  have Q : ContDiffOn ℝ ∞ q D:=by
    intro x X
    exact ((contDiffAt_norm ℝ (nz x X)).inv (norm_ne_zero_iff.mpr (nz x X))).contDiffWithinAt
  have DN : ContDiffOn ℝ ∞ originalActualEuclideanDirection D:=
    actual_euclidean_unit_direction_smooth_on_punctured_space.mono (fun x X=>nz x X)
  have F : ContDiffOn ℝ ∞ f D:=by
    apply V.comp (Q.prodMk DN)
    intro x X
    have r:0<‖x‖:=Rn.trans_lt X
    have h₁ : ‖x‖⁻¹≤η:=by
      rw [show η=(η⁻¹)⁻¹ from (inv_inv η).symm]
      exact (inv_le_inv₀ r (inv_pos.mpr η₀)).mpr (Hη.trans X.le)
    apply H
    refine ⟨⟨(inv_pos.mpr r).le,h₁⟩,?_⟩
    change dist (‖x‖⁻¹ • x) 0=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r),inv_mul_cancel₀ r.ne']
  have W (k:ℕ) : ∃C>0,∀x:SpaceModel,R<‖x‖→‖iteratedFDeriv ℝ k q x‖≤C/‖x‖^(k+1):=by
    obtain ⟨C,A,B⟩:=actual_reciprocal_Euclidean_radius_all_derivatives_size k
    exact ⟨C,A,fun x X=>B x (nz x X)⟩
  induction m generalizing n with
  | zero =>
      obtain ⟨C,C₀,B⟩:=original_actual_compact_radius_direction_profile_all_jets R η R₀ η₀ Hη v U Uo H V n
      refine ⟨C,C₀,fun x X=>?_⟩
      simp only [pow_zero,one_mul,add_zero]
      exact B x X
  | succ m ih =>
      have C : ContDiffOn ℝ ∞ (fun x:SpaceModel=>(q x)^m*f x) D:=(Q.pow m).mul F
      obtain ⟨A,A₀,B⟩:=original_actual_far_multiply_all_jets_adds_their_weights R Rn m 1
        (fun x:SpaceModel=>(q x)^m*f x) q C Q ih W n
      refine ⟨A,A₀,fun x X=>?_⟩
      have M : (fun x:SpaceModel=>(q x)^(m+1)*f x)=
          (fun x:SpaceModel=>(q x)^m*f x*q x):=by
        funext y
        rw [pow_succ]
        ring
      change ‖iteratedFDeriv ℝ n (fun y:SpaceModel=>(q y)^(m+1)*f y) x‖≤_
      rw [M]
      simpa only [Nat.add_assoc] using B x X

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_compact_profile_times_radius_power_all_jets
