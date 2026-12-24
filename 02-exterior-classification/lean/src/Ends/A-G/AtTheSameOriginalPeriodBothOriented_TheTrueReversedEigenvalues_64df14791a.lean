import C30RSeatEndsTheOriginalR20PartlyMissingComponentProducesItsTwoDisjointPhysicalCompletedArmsWithTheTrueSignedOriginalSpacetimeAtEveryRegisteredOverlapR9
import C30RSeatEndsThePositiveNormalOfTheActuallyAttainedAxisOfAnOriginalCompletedArmIsAPositiveMultipleOfAnyChosenOriginalPhysicalRegistrationAtThatSameSeparatedLabelR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Orient the SAME original normalized pair in the incoming arm, using the
true negative period and both true original phases.  The positive constant
relating its first vector to the selected original affine velocity is exposed. -/
theorem both_orientations_of_a_return_on_the_same_genuine_material_axis_mark_have_the_same_positive_half_pair_and_the_true_reciprocal_growth_in_their_original_time
    {H:ClassificationInput (M:=M) (S:=S)}(m:H.originalPhysicalSeparatedDoubleSurface)
    (A:H.ActualDoubleAxisMark m.val)(T a h:ℝ)(ap:1<a)(hp:0<h)
    (fixed:H.originalDoubleKillingLabel T m=m)
    (outgoing:H.framePush T m.val.point (A.gaugedOutgoing h)=a • A.gaugedOutgoing h)
    (incoming:H.framePush T m.val.point (A.gaugedIncoming h)=a⁻¹ • A.gaugedIncoming h)
    (up:Bool):
    let p:=m.val.point;let s:=orientedStationaryTime up T
    let k:=if up then A.gaugedOutgoing h else A.gaugedIncoming h
    let l:=if up then A.gaugedIncoming h else A.gaugedOutgoing h
    H.actualSeparatedStationaryHomeomorph s m.val=m.val ∧ H.flow.eval s p=p ∧
      H.g p k l=1/2 ∧ H.framePush s p k=a • k ∧ H.framePush s p l=a⁻¹ • l ∧
      ∃b:ℝ,0<b ∧ k=b • (A.phase up).2:=by
  classical
  intro p s k l
  obtain ⟨_,_,group,phys⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have rev:H.originalDoubleKillingLabel (-T) m=m:=by
    have q:=group T (-T) m
    rw [neg_add_cancel,(H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow).2.1,fixed] at q
    exact q.symm
  have pf:H.flow.eval T p=p:=(phys T m).symm.trans (congrArg (fun z:H.originalPhysicalSeparatedDoubleSurface=>z.val.point) fixed)
  have pr:H.flow.eval (-T) p=p:=(phys (-T) m).symm.trans (congrArg (fun z:H.originalPhysicalSeparatedDoubleSurface=>z.val.point) rev)
  have backward(x:SpaceTimeModel)(b:ℝ)(nz:b≠0)(ex:H.framePush T p x=b • x):
      H.framePush (-T) p x=b⁻¹ • x:=by
    obtain ⟨law,lin,zero⟩:=H.the_true_stationary_action_on_original_physical_phases_composes_with_the_original_time_sum_and_commutes_with_rescaling_the_physical_velocity
    have rt:H.stationaryPhase T (p,x)=phaseScale b (p,x):=Prod.ext pf ex
    have rr:H.stationaryPhase (-T) (phaseScale b (p,x))=(p,x):=by
      rw [←rt,law,neg_add_cancel,zero]
    rw [lin] at rr
    have z:b • H.framePush (-T) p x=x:=congrArg Prod.snd rr
    exact ((inv_smul_smul₀ nz _).symm.trans (congrArg (b⁻¹ • ·) z))
  have bn: a≠0:=(lt_trans zero_lt_one ap).ne'
  obtain ⟨pos,half⟩:=A.each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis h hp
  cases up
  · change H.actualSeparatedStationaryHomeomorph (-T) m.val=m.val ∧ _
    have half':H.g p (A.gaugedIncoming h) (A.gaugedOutgoing h)=1/2:=by
      obtain ⟨E,g⟩:=H.lorentz p
      have sym (u v:SpaceTimeModel):H.g p u v=H.g p v u:=by rw [g u v,g v u];simp only [mul_comm]
      exact (sym _ _).trans half
    have inc:H.framePush (-T) p (A.gaugedIncoming h)=a • A.gaugedIncoming h:=by
      simpa only [inv_inv] using backward (A.gaugedIncoming h) a⁻¹ (inv_ne_zero bn) incoming
    exact ⟨congrArg Subtype.val rev,pr,half',inc,backward _ a bn outgoing,(2*H.g p (A.gaugedOutgoing h) (A.phase false).2)⁻¹,
      inv_pos.mpr (mul_pos (by norm_num) pos),rfl⟩
  · exact ⟨congrArg Subtype.val fixed,pf,half,outgoing,incoming,h,hp,rfl⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_orientations_of_a_return_on_the_same_genuine_material_axis_mark_have_the_same_positive_half_pair_and_the_true_reciprocal_growth_in_their_original_time
