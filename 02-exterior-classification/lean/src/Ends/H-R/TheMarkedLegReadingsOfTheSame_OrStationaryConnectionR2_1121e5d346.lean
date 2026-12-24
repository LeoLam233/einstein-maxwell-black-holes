import C30RSeatEndsTheActualMeasuredBoostBetweenMovingObserverAxesIsJointlySmoothInRealTimeAndAngleR5
import C30RSeatEndsOneObserverWritesTheActualTwoMovingMaterialNormalAxesSmoothlyOnItsWholeOpenFootprintR3
import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsTheCommonMarkedMaterialMiddleOfAnActualPartlyMissingComponentSendsEveryGenuinePositiveNormalEventThroughTheOriginalClockWithItsOwnMeasuredMultiplierR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Use precisely the two leg readings already obtained in constructing the
four-dimensional signed inverse. In smooth angular coordinates the leg values
are the old null-foot columns multiplied by their own written smooth positive
coefficients. This applies to any such pair, not a new choice of observer. -/
theorem the_two_original_marked_axis_readings_of_the_signed_middle_make_the_normal_multiplier_in_that_same_frame_jointly_smooth_near_each_actual_source_and_recipient
    (H:ClassificationInput (M:=M) (S:=S))(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(L:Set H.originalPhysicalSeparatedDoubleSurface)
    (native:∀m∈L,SameOriginalMaterialObserverLegReading H B h m):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,Ω);let P:=H.originalDoubleKillingLabel
    ∃ch:ChartedSpace Ω X,letI:=ch
      IsManifold I ∞ X ∧ ∀(z:ℝ×X),z.2∈L→P z.1 z.2∈L→
        ContMDiffAt (RModel.prod I) RModel ∞ (fun w:ℝ×X=>theGenuineMarkedMiddleGain B h w.1 w.2) z:=by
  classical
  intro X I P
  let q:=fun m:X=>m.val.point
  obtain ⟨ch,man,qs,_,act,_,_⟩:=the_original_separated_bifurcation_origins_have_their_own_smooth_two_dimensional_structure_and_the_actual_stationary_flow_acts_smoothly_by_isometries_of_their_true_induced_metric H
  letI :ChartedSpace Ω X:=ch
  letI :IsManifold I ∞ X:=man
  let k:=fun m:X=>(B m).gaugedOutgoing (h m);let n:=fun m:X=>(B m).gaugedIncoming (h m)
  have reg(l:X)(ll:l∈L):
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun m=>chartForward (q l) (q m) (k m)) l ∧
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun m=>chartForward (q l) (q m) (n m)) l:=by
    let A:=B l;let p:=q l;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
    let Q:=A.room.actualAngularLipImmersion;let η:=A.room.actualDoubleAngle∘q
    let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    obtain ⟨a,b,da,db,_,_,θ0,_,rows⟩:=native l ll
    have η0:η l=0:=θ0
    obtain ⟨_,_,_,ds⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
    have derivative:ContMDiffAt I 𝓘(ℝ,Y) ∞ η l:=ds.self_of_nhds.1.comp l (qs l)
    have first:=A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood
    have d₁:ContDiffAt ℝ ∞ (fun z:Y=>a z • col true z) (η l):=by rw [η0];exact da.smul (first.self_of_nhds.2.2.1 true).1
    have d₂:ContDiffAt ℝ ∞ (fun z:Y=>b z • col false z) (η l):=by rw [η0];exact db.smul (first.self_of_nhds.2.2.1 false).1
    have member:∀ᶠ m:X in 𝓝 l,q m∈e.source:=(qs l).continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
    have axes:∀ᶠ m:X in 𝓝 l,chartForward p (q m) (k m)=a (η m) • col true (η m) ∧ chartForward p (q m) (n m)=b (η m) • col false (η m):=by
      filter_upwards [rows,member] with m row inc
      have h₁:=row 1 0
      have h₂:=row 0 1
      have ev:q m=Q (η m):=congrArg Prod.fst h₁
      have v:=congrArg Prod.snd h₁; have w:=congrArg Prod.snd h₂
      change (1:ℝ) • k m + (0:ℝ) • n m=chartBackward p (Q (η m)) ((1:ℝ) • (a (η m) • col true (η m))+(0:ℝ) • (b (η m) • col false (η m))) at v
      change (0:ℝ) • k m + (1:ℝ) • n m=chartBackward p (Q (η m)) ((0:ℝ) • (a (η m) • col true (η m))+(1:ℝ) • (b (η m) • col false (η m))) at w
      simp only [zero_smul,one_smul,add_zero,zero_add] at v w
      have eqBack (j:SpaceTimeModel): (chartBackward p (Q (η m)) j : SpaceTimeModel)=chartBackward p (q m) j :=
        congrArg (fun x:M=>(chartBackward p x j : SpaceTimeModel)) ev.symm
      have undo (j:SpaceTimeModel) : chartForward p (q m) (chartBackward p (Q (η m)) j)=j :=
        (congrArg (chartForward p (q m)) (eqBack j)).trans (chartForward_backward p (q m) inc j)
      exact ⟨(congrArg (chartForward p (q m)) v).trans (undo _),(congrArg (chartForward p (q m)) w).trans (undo _)⟩
    have d₁':ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,SpaceTimeModel) ∞ (fun z:Y=>a z • col true z) (η l):=contMDiffAt_iff_contDiffAt.mpr d₁
    have d₂':ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,SpaceTimeModel) ∞ (fun z:Y=>b z • col false z) (η l):=contMDiffAt_iff_contDiffAt.mpr d₂
    exact ⟨(d₁'.comp l derivative).congr_of_eventuallyEq (axes.mono (fun _ a=>a.1)),(d₂'.comp l derivative).congr_of_eventuallyEq (axes.mono (fun _ a=>a.2))⟩
  exact ⟨ch,man,the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint H q P k n L qs act (fun _ _=>rfl) reg⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_original_marked_axis_readings_of_the_signed_middle_make_the_normal_multiplier_in_that_same_frame_jointly_smooth_near_each_actual_source_and_recipient
