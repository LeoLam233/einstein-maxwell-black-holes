import C30RSeatEndsReturnConjugacy
import C30RSeatEndsPositiveOrigin
import C30RSeatEndsAffineLift
import C30RSeatEndsEveryMarkNonreturn
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem multiplyPhysicalPhases (z:M×SpaceTimeModel)(a b:ℝ):phaseScale a (phaseScale b z)=phaseScale (a*b) z:=
  Prod.ext rfl (smul_smul a b z.2)

/-- The stationary differential at the actual material origin measures
the dilation on the physically displaced affine cut itself. The shift is
not a new parameter: it is `(a-1)*r*d`, where the true origin reaches
the cut at r with speed d. The zero of the dilation in cut coordinates is
exactly -r*d, an attained physical event with the reciprocal true velocity. -/
theorem a_fixed_physical_origin_and_an_attained_affine_cut_have_identical_true_stationary_dilation_and_the_original_event_at_the_exact_affine_fixed_coordinate
    (H:ClassificationInput (M:=M) (S:=S))(z w:M×SpaceTimeModel)(T a r d:ℝ)
    (ap:0<a)(ret:H.stationaryPhase T z=phaseScale a z)
    (h:ActualAffineRead H z w (r,d)):
    let B:ℝ×ℝ:=((a-1)*r*d,a⁻¹)
    ActualAffineRead H w (H.stationaryPhase T w) B ∧
    (-r*d)∈H.originalCenteredAffineDomain w ∧ H.originalCenteredAffinePhase w (-r*d)=phaseScale d⁻¹ z ∧
    ∀u:ℝ,readLift B (u-r*d)+r*d=a*u:=by
  intro B
  obtain ⟨o,zero⟩:=true_zero_read H z
  have single:phaseScale (1:ℝ) z=z:=Prod.ext rfl (one_smul ℝ z.2)
  have at0:ActualAffineRead H z (H.stationaryPhase T z) (0,a⁻¹):=by
    refine ⟨o,inv_pos.mpr ap,?_⟩
    rw [ret,multiplyPhysicalPhases,inv_mul_cancel₀ ap.ne',single];exact zero
  obtain ⟨_,bij,maps⟩:=genuine_affine_translation_of_the_original_maximal_parameter_domain H z z T (0,a⁻¹) at0
  have time:readLift (0,a⁻¹) r=a*r:=by change r/a⁻¹+0=a*r;rw [div_inv_eq_mul,add_zero,mul_comm]
  have ar:a*r∈H.originalCenteredAffineDomain z:=time ▸ bij.mapsTo h.1
  have flight:=maps r h.1
  rw [time,h.2.2] at flight
  obtain ⟨_,lin,_⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
  rw [lin,multiplyPhysicalPhases] at flight
  obtain ⟨dt,_,actual⟩:=H.two_marked_phases_on_one_actual_signed_maximal_geodesic_pay_the_exact_signed_parameter_difference_and_reciprocal_speed_for_the_direct_flight_between_the_marks z w (H.stationaryPhase T w) r (a*r) d (a⁻¹*d) h.1 ar h.2.1 (mul_pos (inv_pos.mpr ap) h.2.1) h.2.2 flight
  have eq:(a*r-r)*d=(a-1)*r*d:=by ring
  rw [eq] at dt actual
  have div:(a⁻¹*d)/d=a⁻¹:=by field_simp [h.2.1.ne']
  rw [div] at actual
  have back:=actual_read_reverses h
  refine ⟨⟨dt,inv_pos.mpr ap,actual⟩,back.1,back.2.2,?_⟩
  intro u;change (u-r*d)/a⁻¹+((a-1)*r*d)+r*d=a*u
  rw [div_inv_eq_mul];ring

/-- On the overlap of the original ordinary and material regions, every
positive return of that same separated origin determines the unique return
of the actual R20 phase, including the shift and its speed. In particular
no change of normal gauge, auxiliary mark or replacement of the cut can
change the dilation used on this overlap. Both time signs use the
outwards-oriented affine gauge of their own original axis. -/
theorem every_ordinary_R20_material_incidence_compares_its_unique_affine_return_to_its_true_geometrical_bifurcation_boost_and_recovers_its_actual_origin
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (y:edgeOf R.sectionSet)(ord:y.val.point∉H.HplusClosed∩H.HminusClosed)
    (o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (origin:H.OriginalSignedCutRayOrigin (k y).1 (k y).2 o):
    let up:=(k y).1;let w:=(k y).2
    ∃(A:H.ActualDoubleAxisMark o)(r d:ℝ),0<r ∧ ActualAffineRead H (A.phase up) w (r,d) ∧
    ∀T:ℝ,0<T→H.actualSeparatedStationaryHomeomorph (if up then T else -T) o=o→
      let t:=if up then T else -T
      ∃a:ℝ,1<a ∧ 0<Real.log a/T ∧ H.stationaryPhase t (A.phase up)=phaseScale a (A.phase up) ∧
        (∀e:ℝ×ℝ,ActualAffineRead H w (H.stationaryPhase t w) e ↔ e=((a-1)*r*d,a⁻¹)) ∧
        (-r*d)∈H.originalCenteredAffineDomain w ∧
        H.originalCenteredAffinePhase w (-r*d)=phaseScale d⁻¹ (A.phase up) ∧
        ∀u:ℝ,readLift ((a-1)*r*d,a⁻¹) (u-r*d)+r*d=a*u:=by
  intro up w
  obtain ⟨A,r,d,rp,hr,dp,rd,ret⟩:=
    every_positive_stationary_return_at_an_actual_double_origin_carrying_an_ordinary_R20_label_has_strictly_positive_physical_boost_exponent R mk y ord o origin
  have h:ActualAffineRead H (A.phase up) w (r,d):=⟨hr,dp,rd⟩
  refine ⟨A,r,d,rp,h,?_⟩
  intro T tp fix t
  obtain ⟨a,gain,logpos,axis⟩:=ret T tp fix
  let B:ℝ×ℝ:=((a-1)*r*d,a⁻¹)
  obtain ⟨readB,bd,bph,model⟩:=
    a_fixed_physical_origin_and_an_attained_affine_cut_have_identical_true_stationary_dilation_and_the_original_event_at_the_exact_affine_fixed_coordinate H (A.phase up) w t a r d (zero_lt_one.trans gain) axis h
  have back:=actual_read_reverses readB
  have reach:H.originalSameOrientedAffineGenerator (H.stationaryPhase t w) w:=
    ⟨(reverseRead B).1,back.1,(reverseRead B).2,back.2.1,back.2.2⟩
  obtain ⟨nz,anti⟩:=every_intrinsic_ordinary_mark_on_the_real_edge_misses_this_actual_cut_at_every_positive_time R mk y ord
  have no(s:ℝ)(hs:s∈H.originalCenteredAffineDomain w)(pos:0<s):(H.originalCenteredAffinePhase w s).1≠w.1:=by
    intro same;apply anti s hs pos
    rw [same,(mk y).1];exact H.actualS1_ambient_projection_of_actual_labelled_closure_reads_same_original_ambient_closure R.sectionSet _ y.property.1
  obtain ⟨v,_,unique⟩:=true_unique_read_to_a_nonreturning_receiver H (H.stationaryPhase t w) w nz no reach
  refine ⟨a,gain,logpos,axis,?_,bd,bph,model⟩
  intro e
  constructor
  · intro he
    have both:reverseRead e=reverseRead B:=(unique _ (actual_read_reverses he)).trans (unique _ back).symm
    exact (reverse_read_twice he.2.1).symm.trans ((congrArg reverseRead both).trans (reverse_read_twice readB.2.1))
  · rintro rfl;exact readB
/-- Both written time-sign conventions give the same *forward* unit-gauge
metric eigenvalue, in every independent true registered corner chart at the
given material origin. This is the literal equality used to glue the
ordinary return on an overlap to the material function. -/
theorem the_inverse_speed_of_every_actual_ordinary_material_cut_return_agrees_with_the_forward_physical_half_pair_measurement_in_every_registered_frame
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (y:edgeOf R.sectionSet)(ord:y.val.point∉H.HplusClosed∩H.HminusClosed)
    (m:H.originalPhysicalSeparatedDoubleSurface)
    (origin:H.OriginalSignedCutRayOrigin (k y).1 (k y).2 m.val)(T:ℝ)(tp:0<T)
    (fix:H.originalDoubleKillingLabel T m=m):
    let up:=(k y).1;let w:=(k y).2;let t:=if up then T else -T
    ∃e:ℝ×ℝ,ActualAffineRead H w (H.stationaryPhase t w) e ∧
      (∀e',ActualAffineRead H w (H.stationaryPhase t w) e'→e'=e) ∧
      1<e.2⁻¹ ∧ ∀B:H.ActualDoubleAxisMark m.val,
        2*H.g m.val.point (H.framePush T m.val.point (B.gaugedOutgoing 1)) (B.gaugedIncoming 1)=e.2⁻¹:=by
  intro up w t
  have gr:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have back:H.originalDoubleKillingLabel (-T) m=m:=by
    have q:=gr.2.2.1 T (-T) m
    rw [neg_add_cancel,gr.2.1,fix] at q;exact q.symm
  have oriented:H.actualSeparatedStationaryHomeomorph t m.val=m.val:=by
    dsimp only [t]
    split
    · exact congrArg Subtype.val fix
    · exact congrArg Subtype.val back
  obtain ⟨A,r,d,_,_,all⟩:=every_ordinary_R20_material_incidence_compares_its_unique_affine_return_to_its_true_geometrical_bifurcation_boost_and_recovers_its_actual_origin R mk y ord m.val origin
  obtain ⟨a,gt,_,axis,only,_,_,_⟩:=all T tp oriented
  let e:ℝ×ℝ:=((a-1)*r*d,a⁻¹)
  have ap:0<a:=zero_lt_one.trans gt
  have fwd:H.stationaryPhase T (A.phase true)=phaseScale a (A.phase true):=by
    cases h:up with
    | true=>
      have q:H.stationaryPhase (if up then T else -T) (A.phase up)=phaseScale a (A.phase up):=axis
      simpa only [h,ite_true] using q
    | false=>
      have q:H.stationaryPhase (-T) (A.phase false)=phaseScale a (A.phase false):=by
        have v:H.stationaryPhase (if up then T else -T) (A.phase up)=phaseScale a (A.phase up):=axis
        simpa only [h,Bool.false_eq_true,ite_false] using v
      have rev:H.stationaryPhase (-T) (A.phase true)=phaseScale a⁻¹ (A.phase true):=
        the_other_actual_normal_of_a_returning_physical_corner_has_the_reciprocal_measured_multiplier A false (-T) a ap (congrArg Subtype.val back) q
      obtain ⟨grp,lin,id₀⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
      have both:=congrArg (fun z:M×SpaceTimeModel=>H.stationaryPhase T z) rev
      change H.stationaryPhase T (H.stationaryPhase (-T) (A.phase true))=H.stationaryPhase T (phaseScale a⁻¹ (A.phase true)) at both
      rw [grp,add_neg_cancel,id₀,lin] at both
      have v:=congrArg (phaseScale a) both
      rw [multiplyPhysicalPhases,mul_inv_cancel₀ ap.ne'] at v
      exact ((show phaseScale (1:ℝ) (H.stationaryPhase T (A.phase true))=H.stationaryPhase T (A.phase true) from Prod.ext rfl (one_smul ℝ _)).symm.trans v.symm)
  have gain:e.2⁻¹=a:=inv_inv a
  refine ⟨e,(only e).mpr rfl,fun e' z=>(only e').mp z,gain.symm ▸ gt,?_⟩
  intro B
  have at0:H.actualSeparatedStationaryHomeomorph 0 m.val=m.val:=congrArg Subtype.val (gr.2.1 m)
  have same:H.stationaryPhase T (B.phase true)=phaseScale a (B.phase true):=
    (every_independently_marked_transported_actual_bifurcation_axis_has_the_same_angular_period_multiplier A 0 at0 B true T a).mpr fwd
  let q:=m.val.point;let v:=B.gaugedOutgoing 1;let n:=B.gaugedIncoming 1
  have N:H.g q v n=1/2:=(B.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis 1 one_pos).2
  have raw:H.framePush T q (B.phase true).2=a • (B.phase true).2:=congrArg Prod.snd same
  have ev:H.framePush T q v=a • v:=by
    simpa only [v,ActualDoubleAxisMark.gaugedOutgoing,one_smul] using raw
  have mul:H.g q (a • v) n=a*H.g q v n:=congrArg (fun j:SpaceTimeModel→L[ℝ]ℝ=>j n) ((H.g q).map_smul a v)
  change 2*H.g q (H.framePush T q v) n=e.2⁻¹
  rw [ev,mul,N,gain];ring


end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_fixed_physical_origin_and_an_attained_affine_cut_have_identical_true_stationary_dilation_and_the_original_event_at_the_exact_affine_fixed_coordinate
#print axioms EMClassification.C30RSeatEnds.every_ordinary_R20_material_incidence_compares_its_unique_affine_return_to_its_true_geometrical_bifurcation_boost_and_recovers_its_actual_origin

#print axioms EMClassification.C30RSeatEnds.the_inverse_speed_of_every_actual_ordinary_material_cut_return_agrees_with_the_forward_physical_half_pair_measurement_in_every_registered_frame
