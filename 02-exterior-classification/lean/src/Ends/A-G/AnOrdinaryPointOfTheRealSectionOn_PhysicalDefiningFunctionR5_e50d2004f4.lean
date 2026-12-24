import C30RSeatEndsPositiveOrigin
import C30RSeatEndsEveryMarkNonreturn
import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
import TOD6_OTHER_END_ACTUAL_C30R_ON_EVERY_ATTAINED_SIGNED_AFFINE_PARAMETER_THE_ORIGINAL_MAXIMAL_GEODESIC_IS_THE_CANONICAL_TRUE_SPACETIME_EXPONENTIAL_OF_THE_SCALED_INITIAL_VECTOR_EVEN_ON_THE_NEGATIVE_SIDE_R3
open Set Function Filter Metric Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem scaled_unit_flight_at_a_true_attained_affine_time
    (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel){s:ℝ}(hs:s∈H.originalCenteredAffineDomain z):
    H.Flight 1 (phaseScale s z) (phaseScale s (H.originalCenteredAffinePhase z s)):=by
  let G:=H.originalCenteredAffinePhase z
  obtain ⟨_,conv,zero,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have at0:0∈H.originalCenteredAffineDomain z:=(true_zero_read H z).1
  have domain(t:ℝ)(ht:t∈Icc (0:ℝ) 1):s*t∈H.originalCenteredAffineDomain z:=by
    rcases le_total 0 s with pos|neg
    · exact conv _ at0 _ hs ⟨mul_nonneg pos ht.1,by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 pos⟩
    · exact conv _ hs _ at0 ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left ht.2 neg,mul_nonpos_of_nonpos_of_nonneg neg ht.1⟩
  refine ⟨zero_le_one,fun u:ℝ=>phaseScale s (G (s*u)),?_,?_,fun u hu=>(geo _ (domain u hu)).affine_scale⟩
  · simp only [mul_zero,show G 0=z from zero]
  · simp only [mul_one]; rfl

/-- The affine phase of the old ordinary cut may have been registered with
another corner foot.  In ANY chosen material mark and ANY positive
observer normalization, the old event is a strictly positive affine
distance on the same axis. The genuine one-dimensional Exp is smooth
along that axis there, its actual velocity is a positive multiple of the
old physical mark, and every actual spacelike defining function is
transverse on that very radius. -/
theorem an_ordinary_event_of_the_original_signed_section_reached_from_a_real_double_origin_is_on_the_positive_axis_of_every_registered_frame_with_its_actual_nonzero_transverse_affine_derivative
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (y:edgeOf R.sectionSet)(ord:y.val.point∉H.HplusClosed∩H.HminusClosed)
    (m:H.originalPhysicalSeparatedDoubleSurface)(org:H.OriginalSignedCutRayOrigin (k y).1 (k y).2 m.val)
    (A:H.ActualDoubleAxisMark m.val)(f:ℝ)(fp:0<f):
    let b:=(k y).1;let w:=(k y).2
    let z:M×SpaceTimeModel:=(m.val.point,if b then A.gaugedOutgoing f else A.gaugedIncoming f)
    let F:=fun s:ℝ=>H.actualExpBase (z.1,s • z.2)
    ∃r>0,∃d>0,r∈H.originalCenteredAffineDomain z ∧ H.originalCenteredAffinePhase z r=phaseScale d w ∧
      F r=y.val.point ∧
      (∀ᶠ s in 𝓝 r,H.Flight 1 (phaseScale s z) (phaseScale s (H.originalCenteredAffinePhase z s)) ∧
        F s=(H.originalCenteredAffinePhase z s).1) ∧
      (∀ρ:M→ℝ,MDifferentiableAt STModel RModel ρ y.val.point→
        (∀v:TVec y.val.point,v≠0→mfderiv STModel RModel ρ y.val.point v=0→0<H.g y.val.point v v)→
        fderiv ℝ (ρ∘F) r 1≠0):=by
  classical
  intro b w z F
  obtain ⟨dbl,A₀,old⟩:=org
  have zero:H.actualSeparatedStationaryHomeomorph 0 m.val=m.val:=
    congrArg Subtype.val (H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow.2.1 m)
  have move(o)(eq:H.actualSeparatedStationaryHomeomorph 0 m.val=o)(B:H.ActualDoubleAxisMark o):
      H.originalSameOrientedAffineGenerator (H.stationaryPhase 0 (A.phase b)) (B.phase b):=by
    subst o
    exact (ActualDoubleAxisMark.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label m.val 0 b A B).2
  have rel:=move m.val zero A₀
  rw [H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity.2.2] at rel
  have ray:H.originalSameOrientedAffineGenerator (A.phase b) w:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases.trans rel old
  obtain ⟨s,hs,v,vp,sw⟩:=ray
  have we:w.1=y.val.point:=(mk y).1
  have endS:(H.originalCenteredAffinePhase (A.phase b) s).1=y.val.point:=(congrArg Prod.fst sw).trans we
  have ordinary:y.val.point∈(if b then H.Hplus else H.Hminus):=by
    have c:=(mk y).2.2.2 ord
    cases be:b
    · rw [show (k y).1=false from be] at c
      exact ⟨H.horizonTimeReverse_future_horizon ▸ c.1.1,H.horizonTimeReverse_chronoFuture ▸ c.1.2⟩
    · rw [show (k y).1=true from be] at c;exact c.1
  have sp:=the_physical_signed_affine_read_from_a_genuine_bifurcation_origin_to_its_ordinary_sheet_is_strictly_positive dbl A b s hs (endS.symm ▸ ordinary)
  let a:=if b then f else (2*H.g m.val.point (A.gaugedOutgoing f) (A.phase false).2)⁻¹
  have ap:0<a:=by
    dsimp only [a]
    cases be:b
    · exact inv_pos.mpr (mul_pos (by norm_num) (A.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis f fp).1)
    · exact fp
  have same:z=phaseScale a (A.phase b):=by cases be:b <;> simp only [z,a,be,Bool.false_eq_true,ite_false,ite_true] <;> rfl
  obtain ⟨in0,at0⟩:=true_zero_read H z
  obtain ⟨endDom,endVel⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic z (A.phase b) 0 a ap in0 (at0.trans same) s hs
  rw [add_zero] at endDom endVel
  let r:=s/a;let d:=a*v
  have dp:0<d:=mul_pos ap vp
  have endZ:H.originalCenteredAffinePhase z r=phaseScale d w:=by
    change H.originalCenteredAffinePhase z (s/a)=phaseScale (a*v) w
    rw [endVel,sw]
    exact Prod.ext rfl (smul_smul a v w.2)
  let Q:=fun u:ℝ=>(H.originalCenteredAffinePhase z u).1
  have qp:Q r=y.val.point:=(congrArg Prod.fst endZ).trans we
  have win:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z
  have field:∀ᶠ u in 𝓝 r,H.Flight 1 (phaseScale u z) (phaseScale u (H.originalCenteredAffinePhase z u)) ∧ F u=Q u:=by
    filter_upwards [win.1.mem_nhds endDom] with u hu
    exact ⟨scaled_unit_flight_at_a_true_attained_affine_time H z hu,(H.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar z u hu).2⟩
  refine ⟨r,div_pos sp ap,d,dp,endDom,endZ,field.self_of_nhds.2.trans qp,field,?_⟩
  intro ρ rd positive
  have null:H.g y.val.point w.2 w.2=0:=by
    have ray':H.originalSameOrientedAffineGenerator (A.phase b) w:=⟨s,hs,v,vp,sw⟩
    have n:=A.either_actual_outgoing_axis_owns_its_fixed_physical_null_time_orientation_at_every_signed_flight_of_its_entire_true_maximal_ray b w ray'
    have val:=n.1
    have n':H.g w.1 w.2 w.2=0:=by
      cases he:b <;> simp only [he,Bool.false_eq_true,ite_false,ite_true] at val <;>
        change H.g w.1 w.2 w.2=0 at val <;> exact val
    rwa [we] at n'
  have wn:w.2≠0:=(every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mk y ord).1
  have notZero:mfderiv STModel RModel ρ y.val.point w.2≠0:=by
    intro bad
    exact (not_lt_of_ge null.le) (positive w.2 wn bad)
  have reg:MDifferentiableAt RModel STModel Q r ∧ velocity Q r=(H.originalCenteredAffinePhase z r).2:=(win.2.2.2.2 r endDom).physical_jet
  have germ:(ρ∘F)=ᶠ[𝓝 r](ρ∘Q):=by
    filter_upwards [field] with t ht
    exact congrArg ρ ht.2
  have rd' : MDifferentiableAt STModel RModel ρ (Q r) := by rw [qp]; exact rd
  have chain := mfderiv_comp_apply (I:=RModel) (I':=STModel) (I'':=RModel) (f:=Q) (g:=ρ) r rd' reg.1 (1:ℝ)
  rw [germ.fderiv_eq]
  have linear : fderiv ℝ (ρ∘Q) r (1:ℝ) = mfderiv STModel RModel ρ (Q r) (velocity Q r) := by
    rw [← mfderiv_eq_fderiv (f:=ρ∘Q)]
    exact chain
  rw [linear,reg.2,qp,show (H.originalCenteredAffinePhase z r).2=d • w.2 from congrArg Prod.snd endZ]
  let D := mfderiv STModel RModel ρ y.val.point
  let u : TVec y.val.point := w.2
  have lm : D (d • u) = d • D u := D.map_smul d u
  change D (d • u) ≠ 0
  rw [lm]
  exact smul_ne_zero dp.ne' (show D u ≠ 0 from notZero)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_ordinary_event_of_the_original_signed_section_reached_from_a_real_double_origin_is_on_the_positive_axis_of_every_registered_frame_with_its_actual_nonzero_transverse_affine_derivative
