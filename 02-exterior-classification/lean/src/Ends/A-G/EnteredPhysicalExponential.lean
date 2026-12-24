import C30RSeatEndsGenuinePositiveRadialExterior
import C30RSeatEndsSignedMaterialDirection
import TOD6_OTHER_END_ACTUAL_C30R_ON_EVERY_ATTAINED_SIGNED_AFFINE_PARAMETER_THE_ORIGINAL_MAXIMAL_GEODESIC_IS_THE_CANONICAL_TRUE_SPACETIME_EXPONENTIAL_OF_THE_SCALED_INITIAL_VECTOR_EVEN_ON_THE_NEGATIVE_SIDE_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_AFFINE_GEODESIC_DOMAIN_FROM_EVERY_PHYSICAL_INITIAL_PHASE_CONTAINS_A_TRUE_POSITIVE_WIDTH_ABOUT_ZERO_BY_THE_ACTUAL_METRIC_IVP_R4
import RAY_ACTUAL_FLIGHT_PHYSICAL_JET_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_PAST_CLOSED_HORIZON_AND_THE_REAL_CHRONOLOGICAL_FUTURE_OF_THE_SELECTED_SATURATED_END_ARE_PRESERVED_BY_EVERY_PHYSICAL_STATIONARY_TIME_WITHOUT_REVERSING_THE_AFFINE_READINGS
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Every attained material event is really on the correct visible original
horizon, not just a point of an abstract immersed null sheet. -/
theorem the_attained_affine_parameter_in_the_original_stationary_cocycle_always_gives_an_event_on_the_same_actual_visible_horizon
    {C:Type*}(H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:ℝ→C→C)
    (B:ℝ→C→ℝ×ℝ)(L:C→M×SpaceTimeModel)(K:ℝ×C→ℝ)
    (zp:∀x,P 0 x=x)(gp:∀s t x,P (s+t) x=P s (P t x))
    (read:∀s x,ActualAffineRead H (L (P s x)) (H.stationaryPhase (orientedStationaryTime up s) (L x)) (B s x)):
    let Q:=if up then H else H.horizonTimeReverse
    (∀x,(L x).1∈Q.Hplus)→(∀w:ℝ×C,(K w,w.2)∈SweptAffineSet (fun s y=>B s (P (-s) y)))→
    ∀w:ℝ×C,(H.originalCenteredAffinePhase (L w.2) (K w)).1∈Q.Hplus:=by
  intro Q start attained w
  obtain ⟨s,eq⟩:=attained w
  let y:=P (-s) w.2
  have yy:P s y=w.2:=by change P s (P (-s) w.2)=w.2;rw [←gp,add_neg_cancel,zp]
  have rt:(B s y).1=K w:=eq
  have moved:=((read s y).2.2)
  rw [yy,rt] at moved
  have p:(H.originalCenteredAffinePhase (L w.2) (K w)).1=Q.flow.eval s (L y).1:=by
    have f:=(congrArg Prod.fst moved)
    change _=H.flow.eval (orientedStationaryTime up s) (L y).1 at f
    have act:Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
    rw [act];exact f
  rw [p]
  exact ⟨Q.actual_Hplus_closed_stationary s (start y).1,show (L y).1∈(Q.flow.eval s) ⁻¹' chronoFuture Q.g Q.timeDirection Q.saturatedEnd from (Q.actual_chronoFuture_saturatedEnd_stationary_preimage s).symm ▸ (start y).2⟩

/-- For the actual spacetime exponential, its original metric IVP gives the
same initial point and the genuine velocity N, so its positive radii enter the
DOC by the physical secant orientation. Its coordinate continuation for r<0
is never used to infer an exterior point. -/
theorem the_actual_transverse_spacetime_exponential_itself_has_its_initial_physical_null_tangent_and_enters_the_original_positive_DOC
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(hp:p∈H.Hplus)(β:ℝ→M)(n k:TVec p)
    (b₀:β 0=p)(db:MDifferentiableAt RModel STModel β 0)(vb:HEq (velocity β 0) k)
    (sheet:∀ᶠ r in 𝓝[>] (0:ℝ),β r∈H.HplusClosed)
    (nn:H.g p n n=0)(kk:H.g p k k=0)(kn:H.g p k n=1)
    (nt:0<H.g p n (H.timeDirection p))(kt:H.g p k (H.timeDirection p)<0):
    let α:=fun r:ℝ=>H.actualExpBase (p,r • n)
    α 0=p ∧ MDifferentiableAt RModel STModel α 0 ∧ HEq (velocity α 0) n ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),α r∈H.outside:=by
  intro α
  let z:M×SpaceTimeModel:=(p,n)
  let γ:=H.originalCenteredAffinePhase z
  let c:ℝ→M:=Prod.fst∘γ
  obtain ⟨δ,dp,band⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis p n
  have zero:(0:ℝ)∈H.originalCenteredAffineDomain z:=band ⟨neg_lt_zero.mpr dp,dp⟩
  obtain ⟨op,_,cen,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have es:α=ᶠ[𝓝 (0:ℝ)] c:=by
    filter_upwards [op.mem_nhds zero] with t ht
    exact (H.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar z t ht).2
  have a₀:α 0=p:=es.self_of_nhds.trans (congrArg Prod.fst cen)
  have jet:=(geo 0 zero).physical_jet
  have md:MDifferentiableAt RModel STModel α 0:=jet.1.congr_of_eventuallyEq es
  have v:velocity α 0=n:=by
    change mfderiv RModel STModel α 0 (1:ℝ)=_
    rw [es.mfderiv_eq]
    exact jet.2.trans (congrArg Prod.snd cen)
  exact ⟨a₀,md,heq_of_eq v,the_normalized_transverse_null_from_a_genuine_material_generator_really_enters_the_original_exterior_on_its_positive_side H p hp α β n k a₀ b₀ md db (heq_of_eq v) vb sheet nn kk kn nt kt⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_attained_affine_parameter_in_the_original_stationary_cocycle_always_gives_an_event_on_the_same_actual_visible_horizon
#print axioms EMClassification.C30RSeatEnds.the_actual_transverse_spacetime_exponential_itself_has_its_initial_physical_null_tangent_and_enters_the_original_positive_DOC
