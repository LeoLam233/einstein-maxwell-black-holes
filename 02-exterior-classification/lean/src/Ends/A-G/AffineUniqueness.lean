import TOD6_OTHER_END_ACTUAL_C30R_ANY_TWO_READINGS_ON_ITS_ORIGINAL_SIGNED_GEODESIC_REBASE_TO_THE_EXACT_PHYSICAL_AFFINE_DIFFERENCE_AND_THE_RATIO_OF_THE_TWO_TRUE_VELOCITY_MULTIPLIERS
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A reading of the *physical* affine geodesic, including its velocity. -/
def ActualAffineRead (H:ClassificationInput (M:=M) (S:=S)) (z w:M×SpaceTimeModel) (b:ℝ×ℝ) : Prop :=
  b.1∈H.originalCenteredAffineDomain z ∧ 0<b.2 ∧ H.originalCenteredAffinePhase z b.1=phaseScale b.2 w

theorem true_zero_read (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel) :
    (0:ℝ)∈H.originalCenteredAffineDomain z ∧ H.originalCenteredAffinePhase z 0=z := by
  obtain ⟨δ,pos,room⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis z.1 z.2
  have hz:(0:ℝ)∈H.originalCenteredAffineDomain z:=room ⟨by linarith,pos⟩
  obtain ⟨P,p0⟩:=hz
  exact ⟨⟨P,p0⟩,((H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z).2.2.2.1 P p0).trans P.start⟩

/-- Positive nonreturn at the *receiving* physical event rules out every
second signed reading, including readings on either side of zero. -/
theorem true_unique_read_to_a_nonreturning_receiver
    (H:ClassificationInput (M:=M) (S:=S)) (z w:M×SpaceTimeModel) (nz:w.2≠0)
    (no:∀t∈H.originalCenteredAffineDomain w,0<t→(H.originalCenteredAffinePhase w t).1≠w.1)
    (reach:H.originalSameOrientedAffineGenerator z w) :
    ∃!b:ℝ×ℝ,ActualAffineRead H z w b := by
  obtain ⟨r,hr,d,dp,ru⟩:=reach
  refine ⟨(r,d),⟨hr,dp,ru⟩,?_⟩
  rintro ⟨s,b⟩ ⟨hs,bp,rv⟩
  have exclude (u v a c:ℝ) (hu:u∈H.originalCenteredAffineDomain z) (hv:v∈H.originalCenteredAffineDomain z)
      (ap:0<a) (cp:0<c) (eu:H.originalCenteredAffinePhase z u=phaseScale a w) (ev:H.originalCenteredAffinePhase z v=phaseScale c w)
      (less:u<v) : False := by
    obtain ⟨inI,_,eq⟩:=H.two_marked_phases_on_one_actual_signed_maximal_geodesic_pay_the_exact_signed_parameter_difference_and_reciprocal_speed_for_the_direct_flight_between_the_marks z w w u v a c hu hv ap cp eu ev
    exact (no _ inI (mul_pos (sub_pos.mpr less) ap)) (show (H.originalCenteredAffinePhase w ((v-u)*a)).1=(phaseScale (c/a) w).1 from congrArg Prod.fst eq)
  have time:s=r:=by
    rcases lt_trichotomy s r with lt|eq|lt
    · exact (exclude s r b d hs hr bp dp rv ru lt).elim
    · exact eq
    · exact (exclude r s d b hr hs dp bp ru rv lt).elim
  subst s
  have v:b • w.2=d • w.2:=congrArg Prod.snd (rv.symm.trans ru)
  have n:=congrArg norm v
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos bp,abs_of_pos dp] at n
  exact Prod.ext rfl (mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) n)

def reverseRead (b:ℝ×ℝ) : ℝ×ℝ := (-b.1*b.2,b.2⁻¹)

theorem actual_read_reverses {H:ClassificationInput (M:=M) (S:=S)} {z w:M×SpaceTimeModel} {b:ℝ×ℝ}
    (r:ActualAffineRead H z w b) : ActualAffineRead H w z (reverseRead b) := by
  obtain ⟨d,p⟩:=H.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time z w b.1 b.2 r.2.1 r.1 r.2.2
  exact ⟨d,inv_pos.mpr r.2.1,p⟩

theorem reverse_read_twice {b:ℝ×ℝ} (bp:0<b.2) : reverseRead (reverseRead b)=b := by
  rcases b with ⟨t,d⟩
  apply Prod.ext
  · change -(-t*d)*d⁻¹=t
    have n:d≠0:=bp.ne'
    field_simp
  · exact inv_inv d

theorem true_unique_read_in_both_directions
    (H:ClassificationInput (M:=M) (S:=S)) (z w:M×SpaceTimeModel) (nz:w.2≠0)
    (no:∀t∈H.originalCenteredAffineDomain w,0<t→(H.originalCenteredAffinePhase w t).1≠w.1)
    (reach:H.originalSameOrientedAffineGenerator z w) :
    ∃b:ℝ×ℝ,ActualAffineRead H z w b ∧ ActualAffineRead H w z (reverseRead b) ∧
      (∀e,ActualAffineRead H z w e→e=b) ∧ (∀e,ActualAffineRead H w z e→e=reverseRead b) := by
  obtain ⟨b,h,only⟩:=true_unique_read_to_a_nonreturning_receiver H z w nz no reach
  refine ⟨b,h,actual_read_reverses h,only,?_⟩
  intro e he
  exact (reverse_read_twice he.2.1).symm.trans (congrArg reverseRead (only _ (actual_read_reverses he)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.true_unique_read_in_both_directions
