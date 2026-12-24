import TOD2_FORWARD_KN_ACTUAL_PROPER_LOCAL_INVERTIBILITY_ON_THE_CONNECTED_ORIGINAL_SECTION_MAKES_THE_ROUND_RADIAL_DEVELOPMENT_GLOBALLY_SINGLE_VALUED_WITHOUT_ANY_AFFINE_LIMIT_OR_JACOBIAN_RATE_M71
import TOD2_FORWARD_KN_ACTUAL_ONE_GLOBAL_ROUND_SHELL_AND_THE_TRUE_OUTER_ESCAPE_FORCE_AN_ORIGINAL_INNER_LABEL_EVEN_IF_THE_FINITE_CUT_INDEX_WAS_NOT_ASSUMED_NONEMPTY_M73
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem kn_actual_the_raw_round_section_with_its_true_finite_end_exhaustion_produces_the_whole_mass_shell_its_only_inner_label_and_its_registered_logarithmic_product_without_postulating_any_global_developing_chart
    {B I:Type*} [TopologicalSpace B] [T2Space B] [PreconnectedSpace B] [Fintype I] (b:B)
    (Y:B→SpaceModel) (loc:IsLocalHomeomorph Y) (c:SpaceModel) (μ d:ℝ) (mp:0<μ) (dn:0≤d)
    (p N:B→ℝ) (pc:Continuous p) (nc:Continuous N) (pp:∀x,0<p x) (np:∀x,0<N x) (sq:∀x,p x^2-N x^2=d^2)
    (distY:∀x,dist (Y x) c=μ*(p x+N x))
    (T:I→ℕ→Set B) (O:ℕ→Set B) (td:∀i,Antitone (T i)) (od:Antitone O)
    (opened:∀i n,IsOpen (T i n)) (lives:∀i n,(T i n).Nonempty) (dis:∀i j,i≠j→∀n,Disjoint (T i n) (T j n))
    (core:∀n,IsCompact ((⋃i,T i n)∪O n)ᶜ) (ends:∀i (ε:ℝ),0<ε→∃n,∀x∈T i n,N x<ε)
    (far:∀k:ℝ,∃n,∀x∈O n,k<p x) :
    let κ:=actualRoundLapseScale d
    let Z:=fun x=>(μ*κ)⁻¹ • (Y x-c)
    (∃E:B≃ₜactualRecoveryRadialExterior c (μ*d),∀x,(E x).val=Y x) ∧
    (∃! _i:I,True) ∧ ∃P:B≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere,
      ∀x,(P x).1.val=Real.log (p x+N x)-Real.log κ ∧ (P x).2.val=Real.exp (-(P x).1.val) • Z x:=by
  intro κ Z
  have high (k:ℝ):∃n,∀x∈O n,k<dist (Y x) c:=by
    obtain ⟨n,h⟩:=far (k/μ)
    refine ⟨n,?_⟩
    intro x hx
    have t: k<p x*μ := (div_lt_iff₀ mp).mp (h x hx)
    rw [distY,mul_add,mul_comm μ (p x)]
    exact t.trans (lt_add_of_pos_right _ (mul_pos mp (np x)))
  obtain ⟨inside,strip,_⟩:=kn_actual_the_original_finite_inner_lapse_decay_and_outer_escape_pay_every_compact_developing_strip_with_no_postulated_properness_or_inner_angular_limit
    Y loc.continuous c μ d mp dn p N pp np sq distY T O td od core ends high
  obtain ⟨E,hE⟩:=kn_actual_the_true_complete_round_radial_strips_and_connected_original_section_force_global_univalence_without_any_marked_far_fiber_or_second_derivative_bound b Y loc c (μ*d) (mul_nonneg mp.le dn) inside strip
  let _ : Nonempty I := kn_actual_a_full_positive_radius_exterior_with_a_finite_original_end_exhaustion_and_escaping_outer_tail_has_at_least_one_original_inner_label_without_a_boundary_existence_assumption Y c (μ*d) (mul_nonneg mp.le dn) E hE T O core high
  exact ⟨⟨E,hE⟩,kn_actual_an_unscaled_original_radial_homeomorphism_and_the_physical_ends_automatically_give_one_inner_label_and_the_same_globally_registered_round_product_in_both_extremality_cases
    Y c μ d mp dn E hE p N pc nc pp np sq distY T O td opened lives dis core ends far⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_raw_round_section_with_its_true_finite_end_exhaustion_produces_the_whole_mass_shell_its_only_inner_label_and_its_registered_logarithmic_product_without_postulating_any_global_developing_chart
