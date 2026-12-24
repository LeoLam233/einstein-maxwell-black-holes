import TOD2_FORWARD_KN_ACTUAL_THE_RAW_MASS_SHELL_IS_ONE_GENUINE_RECENTERED_DILATION_OF_THE_STANDARD_ROUND_EXTERIOR_PRESERVING_ALL_ORIGINAL_ANGULAR_LABELS_M71
import integration_tod3.RecoveryActualRoundOneOriginalEnd
import TOD2_FORWARD_KN_ACTUAL_FINITE_INNER_ENDS_WITH_TRUE_LAPSE_TENDING_TO_ZERO_AND_THE_ORIGINAL_OUTER_END_AUTOMATICALLY_MAKE_ALL_RAW_ROUND_DEVELOPING_STRIPS_COMPACT_M66

namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem kn_actual_an_unscaled_original_radial_homeomorphism_and_the_physical_ends_automatically_give_one_inner_label_and_the_same_globally_registered_round_product_in_both_extremality_cases
    {B I:Type*} [TopologicalSpace B] [Fintype I] [Nonempty I]
    (Y:B→SpaceModel) (c:SpaceModel) (μ d:ℝ) (mp:0<μ) (dn:0≤d)
    (E:B≃ₜactualRecoveryRadialExterior c (μ*d)) (read:∀x,(E x).val=Y x)
    (p N:B→ℝ) (pc:Continuous p) (nc:Continuous N) (pp:∀x,0<p x) (np:∀x,0<N x) (sq:∀x,p x^2-N x^2=d^2)
    (distY:∀x,dist (Y x) c=μ*(p x+N x))
    (T:I→ℕ→Set B) (O:ℕ→Set B) (td:∀i,Antitone (T i))
    (opened:∀i n,IsOpen (T i n)) (lives:∀i n,(T i n).Nonempty) (dis:∀i j,i≠j→∀n,Disjoint (T i n) (T j n))
    (core:∀n,IsCompact ((⋃i,T i n)∪O n)ᶜ) (ends:∀i (ε:ℝ),0<ε→∃n,∀x∈T i n,N x<ε)
    (far:∀k:ℝ,∃n,∀x∈O n,k<p x) :
    let κ:=actualRoundLapseScale d
    let Z:=fun x=>(μ*κ)⁻¹ • (Y x-c)
    (∃! _i:I,True) ∧ ∃P:B≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere,
      ∀x,(P x).1.val=Real.log (p x+N x)-Real.log κ ∧ (P x).2.val=Real.exp (-(P x).1.val) • Z x:=by
  intro κ Z
  have kp:0<κ:=actual_round_lapse_scale_positive d
  have lp:0<μ*κ:=mul_pos mp kp
  have low:μ*d=(μ*κ)*actualRoundInnerRadius d:=by
    change μ*d=(μ*κ)*(d/κ)
    field_simp [kp.ne']
  let K:=knActualUnscaledMassShellDilation c (μ*κ) (μ*d) (actualRoundInnerRadius d) lp low
  let F:=E.trans K
  have f (x:B):(F x).val=Z x:=by
    change (μ*κ)⁻¹ • ((E x).val-c)=(μ*κ)⁻¹ • (Y x-c)
    rw [read]
  have dZ (x:B):dist (Z x) 0=actualRoundLapseRadius d (p x) (N x):=by
    rw [dist_zero_right]
    change ‖(μ*κ)⁻¹ • (Y x-c)‖=(p x+N x)/κ
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr lp).le,←dist_eq_norm,distY]
    field_simp [mp.ne',kp.ne']
  have nFar (b:ℝ):∃n,∀x∈O n,b≤N x:=by
    obtain ⟨n,high⟩:=far (b+d)
    refine ⟨n,?_⟩
    intro x hx
    have h:=kn_actual_the_positive_original_scalar_branch_bounds_the_excess_of_each_developing_radius_above_its_true_inner_radius_by_twice_the_unscaled_lapse 1 (p x) (N x) d (by norm_num) (pp x) (np x) dn (sq x)
    norm_num at h
    linarith only [h.2,high x hx]
  have one:=actual_round_development_has_one_original_inner_label Z 0 d dn F f p N pc nc pp np sq dZ T O td opened lives dis core ends nFar
  let ℓ:=fun x=>Real.log (p x+N x)-Real.log κ
  have rad (x:B):dist (Z x) 0=Real.exp (ℓ x):=(dZ x).trans (actual_round_exponential_level_reads_lapse_radius d (p x) (N x) (pp x) (np x)).symm
  obtain ⟨P,ht⟩:=actual_recovery_one_global_round_product_same_coordinates Z ℓ 0 (actualRoundInnerRadius d) (actual_round_inner_radius_cases d dn).2.2 F f rad
  refine ⟨one,P,?_⟩
  intro x
  refine ⟨(ht x).1,?_⟩
  rw [(ht x).1]
  simpa only [sub_zero] using (ht x).2

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_an_unscaled_original_radial_homeomorphism_and_the_physical_ends_automatically_give_one_inner_label_and_the_same_globally_registered_round_product_in_both_extremality_cases
