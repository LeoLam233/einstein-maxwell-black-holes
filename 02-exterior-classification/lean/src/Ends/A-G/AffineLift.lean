import C30RSeatEndsAffineUniqueness
import TOD6_OTHER_END_ACTUAL_C30R_THE_STATIONARY_ACTION_OF_THE_ORIGINAL_LORENTZ_METRIC_IS_A_TRUE_GROUP_ON_ORIGINAL_TANGENT_PHASES_AND_COMMUTES_WITH_POSITIVE_VELOCITY_SCALING
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def readLift (b:ℝ×ℝ) (u:ℝ) : ℝ := u/b.2+b.1

/-- One true physical flight to a stationary image gives an increasing affine
bijection of the entire two maximal parameter domains, and its tangent scale.
No global geodesic completeness or monotonicity of the stationary translates
is used. -/
theorem genuine_affine_translation_of_the_original_maximal_parameter_domain
    (H:ClassificationInput (M:=M) (S:=S)) (y w:M×SpaceTimeModel) (s:ℝ) (b:ℝ×ℝ)
    (r:ActualAffineRead H w (H.stationaryPhase s y) b) :
    StrictMono (readLift b) ∧ BijOn (readLift b) (H.originalCenteredAffineDomain y) (H.originalCenteredAffineDomain w) ∧
      ∀u∈H.originalCenteredAffineDomain y,H.originalCenteredAffinePhase w (readLift b u)=
        phaseScale b.2 (H.stationaryPhase s (H.originalCenteredAffinePhase y u)) := by
  let z:=H.stationaryPhase s y
  obtain ⟨dom,cov⟩:=H.the_actual_stationary_isometry_commutes_at_every_attained_signed_affine_parameter_with_the_original_maximal_geodesic_and_preserves_its_entire_native_parameter_domain s y
  have inc:StrictMono (readLift b):=by
    intro a c ac
    change a/b.2+b.1<c/b.2+b.1
    linarith [div_lt_div_of_pos_right ac r.2.1]
  have go(u:ℝ)(hu:u∈H.originalCenteredAffineDomain y):readLift b u∈H.originalCenteredAffineDomain w ∧
      H.originalCenteredAffinePhase w (readLift b u)=phaseScale b.2 (H.stationaryPhase s (H.originalCenteredAffinePhase y u)):=by
    obtain ⟨hd,eq⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic w z b.1 b.2 r.2.1 r.1 r.2.2 u (dom.symm ▸ hu)
    exact ⟨hd,eq.trans (congrArg (phaseScale b.2) (cov u hu))⟩
  refine ⟨inc,⟨fun u hu=>(go u hu).1,inc.injective.injOn,?_⟩,fun u h=>(go u h).2⟩
  intro v hv
  have re:=actual_read_reverses r
  obtain ⟨hb,_⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic z w (reverseRead b).1 (reverseRead b).2 re.2.1 re.1 re.2.2 v hv
  change v/b.2⁻¹+-b.1*b.2∈H.originalCenteredAffineDomain z at hb
  rw [div_inv_eq_mul] at hb
  refine ⟨v*b.2+-b.1*b.2,dom ▸ hb,?_⟩
  change (v*b.2+-b.1*b.2)/b.2+b.1=v
  field_simp [r.2.1.ne']
  <;> ring

/-- The true affine reading at two successive stationary translates is the
affine composition of the original translations, including the exact speed.
This holds even when different stationary times reach the same affine value. -/
theorem genuine_stationary_read_cocycle {Y:Type*} (H:ClassificationInput (M:=M) (S:=S))
    (k:Y→M×SpaceTimeModel)(P:ℝ→Y→Y)(b:ℝ→Y→ℝ×ℝ)
    (idP:∀y,P 0 y=y)(g:∀s t y,P (s+t) y=P s (P t y))
    (paid:∀s y,let w:=H.stationaryPhase s (k (P (-s) y));ActualAffineRead H (k y) w (b s y) ∧
        ∀e,ActualAffineRead H (k y) w e→e=b s y) :
    ∀s t y,b (s+t) (P s y)=(readLift (b s (P s y)) (b t y).1,(b s (P s y)).2*(b t y).2) := by
  intro s t y
  let y':=P s y
  have back:P (-s) y'=y:=by change P (-s) (P s y)=y;rw [←g,neg_add_cancel,idP]
  have back2:P (-(s+t)) y'=P (-t) y:=by
    change P (-(s+t)) (P s y)=P (-t) y;rw [←g];congr 1;ring
  have b1:= (paid s y').1
  rw [back] at b1
  have b2:=(paid t y).1
  have lift:=genuine_affine_translation_of_the_original_maximal_parameter_domain H (k y) (k y') s (b s y') b1
  apply ((paid (s+t) y').2 _ ?_).symm
  refine ⟨lift.2.1.mapsTo b2.1,mul_pos b1.2.1 b2.2.1,?_⟩
  have eq:=lift.2.2 _ b2.1
  obtain ⟨group,linear,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  rw [b2.2.2,linear,group] at eq
  rw [back2]
  refine eq.trans ?_
  exact Prod.ext rfl (smul_smul _ _ _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.genuine_affine_translation_of_the_original_maximal_parameter_domain
#print axioms EMClassification.C30RSeatEnds.genuine_stationary_read_cocycle
