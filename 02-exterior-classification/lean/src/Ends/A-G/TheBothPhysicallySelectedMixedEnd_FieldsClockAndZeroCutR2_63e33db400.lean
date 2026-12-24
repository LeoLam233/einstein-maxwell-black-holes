import C30RSeatEndsTheWholeCanonicalSharpMetricOnEitherGenuineMixedEndHasOneFiniteUniformRindlerCoverAtEveryTimeAndEveryParameterInTheOriginalCoframeR2
import C30RSeatEndsTheActualThreeLiteralADMPotentialsOfEitherCountedMixedEndHaveSimultaneousSharpRindlerPricesToAllOrdersOnOneFiniteCoverOfItsWholeTrueAngularBodyR2
import C30RSeatEndsBothPositiveNormalReadingsOfTheOriginalTerminalClockDetermineItsWholeStationaryAngularMotionNotOnlyItsReturnPeriodOnTheSameMaterialEnd
import C30RSeatEndsTheWhollyAttainedCountedMaterialCornerCarriesItsActualAllTimeStationaryMotionOnTheExactPhysicalReceivingAngleEvenBeforeOneDifferentiatesItsPositiveNormalSquare
import C30RSeatEndsARealPositiveNormalPairOfTheActualTerminalClockPaysItsOwnPeriodBoostAndCarriesTheIntrinsicRindlerModelOfItsPhysicalClockZeroCut
import C30RSeatEndsTheOneChosenMaterialClockPacketOfAPartlyMissingCountedEndCanReadTheEntireNondegenerateFieldModelOnItsOwnTwoArmsAndOrdinaryAngularMiddleWithoutRechoosingItsWriter
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,RealAnglePlane)
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def OriginalMixedTerminalHasOneCanonicalSharpAllParameterMetricFamilyOnItsVerySamePhysicalFieldCoverClockAndTimeZeroCut
 {C K:Type*}[TopologicalSpace C][TopologicalSpace K](H:ClassificationInput (M:=M) (S:=S))
 {t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)(Qe:ActualNormalizedErnstPotentials H)(P:StationaryFlow C)(mark:C→K)(t:M→ℝ)(zero:ℝ→C→M):Prop :=
 Continuous mark ∧ Injective mark ∧ Surjective mark ∧
 ∃ (κ T a η:ℝ)(Y:(ℝ×ℝ)×K→M)(X:ℝ→ℝ→C→M)(ρ:M→ℝ),
 0<κ ∧ 0<T ∧ 1<a ∧ a=Real.exp (κ*T) ∧ 0<η ∧ (∀y,P.eval T y=y) ∧
 OriginalFiniteTrueAllTimeRindlerAtlas H Y κ ∧ OriginalFiniteFullPhysicalRindlerPotentialCover H adm Y κ ∧ OriginalFiniteFullAllParameterPhysicalSharpRindlerCover H adm Qe Y κ ∧
 OriginalActualRindlerZeroSectionsAndUniformTimeLegOnTheSameTube H Y κ ∧
 (∀s y,zero s y=Y ((Real.exp (-s),Real.exp (-s)),mark y)) ∧
 (∀u v:ℝ,(u,v)∈truePositiveNormalSquare η→∀y,X u v y=Y ((u,v),mark y)) ∧
 (∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y,
   X u v y∈H.outside ∧ ρ (X u v y)=Real.sqrt (u*v) ∧ t (X u v y)=(Real.log u-Real.log v)/(2*κ)) ∧
 ∀p∈truePositiveNormalSquare η,(a*p.1,p.2/a)∈truePositiveNormalSquare η→∀m,
   H.flow.eval T (Y (p,m))=Y ((a*p.1,p.2/a),m)

theorem the_same_fully_attained_counted_terminal_packet_has_its_full_sharp_metric_family_in_the_identical_physical_double_normal_writer_and_true_zero_cut
 {C K:Type*}[TopologicalSpace C][TopologicalSpace K][ChartedSpace (ℝ×ℝ) K][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ K][CompactSpace K]
 (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(mark:C≃ₜK)(P:StationaryFlow C)
 (pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
 (κ T η:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)(period:∀y,P.eval T y=y)
 (G:ℝ→ℝ→C→M)(Y:(ℝ×ℝ)×K→M)(q:K→M)(k n:K→SpaceTimeModel)
 (t ρ:M→ℝ)
 (physical:∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y:C,
      G u v y∈H.outside∧ρ (G u v y)=Real.sqrt (u*v)∧t (G u v y)=(Real.log u-Real.log v)/(2*κ))
 (move:∀ s y u v,G u v y∈H.outside→
        H.flow.eval s (G u v y)=G (Real.exp (κ*s)*u) (Real.exp (-(κ*s))*v) (P.eval s y))
 (eqY:∀u v y,Y ((u,v),mark y)=G u v y)
    (signed:∀ m:K,let J₂:=𝓘(ℝ,ℝ×ℝ)
      (∀ᶠ z:(ℝ×ℝ)×K in 𝓝 (0,m),∃E:OpenPartialHomeomorph ((ℝ×ℝ)×K) M,
        z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt (J₂.prod J₂) STModel ∞ Y z ∧
        ContMDiffAt STModel (J₂.prod J₂) ∞ E.symm (Y z)) ∧
      Y (0,m)=q m ∧
      (∀u v:ℝ×ℝ,(show SpaceTimeModel from mfderiv (J₂.prod J₂) STModel Y (0,m) (u,v))=
        u.1 • k m+u.2 • n m+(show SpaceTimeModel from mfderiv J₂ STModel q m v)) ∧
      H.g (q m) (k m) (k m)=0 ∧ H.g (q m) (n m) (n m)=0 ∧ H.g (q m) (k m) (n m)=1/2 ∧
      FutureCausal H.g H.timeDirection (q m) (k m) ∧ FutureCausal H.g H.timeDirection (q m) (-(n m)) ∧
      ∀v:ℝ×ℝ,let u:SpaceTimeModel:=mfderiv J₂ STModel q m v
        H.g (q m) (k m) u=0 ∧ H.g (q m) (n m) u=0 ∧ (v≠0→0<H.g (q m) u u)) :
   OriginalMixedTerminalHasOneCanonicalSharpAllParameterMetricFamilyOnItsVerySamePhysicalFieldCoverClockAndTimeZeroCut H adm Qe P mark t
     (fun s y=>G (Real.exp (-s)) (Real.exp (-s)) y):=by
 classical
 obtain ⟨ag,inside,move₀,fields⟩:=the_normalized_full_counting_wedge_with_its_actual_continuous_phase_and_the_same_whole_clock_owns_the_true_finite_all_order_rindler_atlas
    H mark mark.surjective P κ T η kp tp ep period G Y q k n (fun A B ap bp lr y=>(physical A B ap bp lr y).1) move eqY signed
 have geom:=the_same_compact_rindler_tube_including_its_actual_omitted_axis_limits_has_totally_geodesic_angular_zero_sections_and_one_true_uniform_timelike_time_leg_together_with_its_spacelike_time_levels
   H Y κ T (Real.exp (κ*T)) η ag ep move₀ fields
 let act:=fun z:ℝ×K=>mark (P.eval z.1 (mark.symm z.2))
 obtain ⟨ac,initial,recur,action⟩:=the_genuine_wholly_attained_end_itself_has_its_full_positive_normal_flow_law_in_the_receiver_of_its_actual_balanced_writer H mark P pc κ T η ep period G Y (fun u v hu hv lr y=>(physical u v hu hv lr y).1) move eqY
 have pot:=both_kinds_of_true_counted_two_normal_end_have_global_finite_angular_quadratic_prices_at_every_order_for_their_literal_original_ADM_potential_triple H adm Y κ T (Real.exp (κ*T)) η kp tp rfl ep act ac initial recur action fields
 have sharp:=the_complete_true_angular_body_and_actual_original_stationary_action_of_either_mixed_end_pay_its_finite_all_parameter_all_time_sharp_metric_book_in_its_own_rindler_rooms H adm Qe qa qb qψ Y κ T η kp tp ep act ac initial recur action fields
 refine ⟨mark.continuous,mark.injective,mark.surjective,κ,T,Real.exp (κ*T),η,Y,G,ρ,kp,tp,ag,rfl,ep,period,fields,pot,sharp,geom,?_,?_,physical,move₀⟩
 · intro s y
   exact (eqY _ _ _).symm
 · intro u v _ y
   exact (eqY _ _ _).symm

theorem the_same_partly_missing_counted_terminal_packet_has_its_full_sharp_metric_family_in_the_identical_two_physical_arms_and_middle_with_its_true_zero_cut
    {H:ClassificationInput (M:=M) (S:=S)}{t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)(Qe:ActualNormalizedErnstPotentials H)
    (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
    [ChartedSpace RealAnglePlane (edgeOf R.sectionSet)]
    [IsManifold I₂ ∞ (edgeOf R.sectionSet)]
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet)) (bOrig:U→H.originalPhysicalSeparatedDoubleSurface)
    (Bpick:(x:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark x.val)
    (c:edgeComponents R.sectionSet) (D:PhysicalReferenceForOneOriginalMark R c)
    (pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
    (mid:C30RTod5ActualMeasuredPartialMiddleTag R c U bOrig)
    (ord:∀y:edgeOf R.sectionSet,y∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y)
    (co:IsOpen c.val)(κ T a d η:ℝ)(G:(ℝ×ℝ)×↥c.val→M)
    (kp:0<κ)(tp:0<T)(gt:1<a)(ep:0<η)(ed:η<d)(rate:κ=Real.log a/T)
    (ax:∀z:U,z.val∈c.val→let m:=bOrig z;let p:=m.val.point
         H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
           H.framePush T p ((Bpick m).gaugedOutgoing u)=a • (Bpick m).gaugedOutgoing u ∧
           H.framePush T p ((Bpick m).gaugedIncoming u)=a⁻¹ • (Bpick m).gaugedIncoming u)
    (X:ℝ→ℝ→↥c.val→M)(t ρ:M→ℝ)(period:∀y,D.P.eval T y=y)
    (pos:∀u v:ℝ,(u,v)∈truePositiveNormalSquare d→∀y,X u v y=G ((u,v),y))
    (physical:∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y,X u v y∈H.outside∧ρ (X u v y)=Real.sqrt (u*v)∧t (X u v y)=(Real.log u-Real.log v)/(2*κ))
    (flow:∀r>0,∀s y,X (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=H.flow.eval s (G ((r,r),D.P.eval (-s) y))) :
     let room:TopologicalSpace.Opens (edgeOf R.sectionSet):=⟨c.val,co⟩
     letI:ChartedSpace RealAnglePlane ↥c.val:=inferInstanceAs (ChartedSpace RealAnglePlane room)
     IsManifold I₂ ∞ ↥c.val→OriginalMeasuredPartialSectorReaders R c P k U bOrig Bpick T a D.P G →
      OriginalMixedTerminalHasOneCanonicalSharpAllParameterMetricFamilyOnItsVerySamePhysicalFieldCoverClockAndTimeZeroCut H adm Qe D.P id t
        (fun s y=>G ((Real.exp (-s),Real.exp (-s)),y)):=by
  classical
  dsimp only
  intro man pack
  obtain ⟨l,cl⟩:=c.property
  letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp
     (show IsCompact c.val from cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1)
  obtain ⟨ae,inside,move⟩:=the_actual_positive_pairs_of_a_balanced_stationary_terminal_clock_recover_the_period_boost_of_its_same_zero_time_diagonal H D.P κ T a d η G X kp tp gt rate ep ed period pos
    (fun A B ap bp sr y=>(physical A B ap bp sr y).1) flow
  obtain ⟨fields,geom⟩:=the_fixed_measured_material_writer_of_this_partly_missing_counted_end_pays_both_original_fields_at_every_sharp_rindler_order_and_its_uniform_timelike_and_spacelike_geometry_on_the_same_full_angle
    R P k U bOrig Bpick c D mid ord co κ T a η G kp gt ep rate ax inside move man pack
  have act₀:=the_true_all_time_readers_of_the_same_balanced_original_end_own_the_whole_two_normal_flow_law_in_its_positive_square H D.P κ d G X kp pos flow
  have incl(p:ℝ×ℝ)(hp:p∈truePositiveNormalSquare η):p∈truePositiveNormalSquare d:=
    ⟨⟨hp.1.1,hp.1.2.trans ed⟩,⟨hp.2.1,hp.2.2.trans ed⟩⟩
  have pot:=both_kinds_of_true_counted_two_normal_end_have_global_finite_angular_quadratic_prices_at_every_order_for_their_literal_original_ADM_potential_triple H adm G κ T a η kp tp ae ep (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2) pc D.P.zero period
     (fun p hp s ht y=>act₀ p (incl p hp) s (incl _ ht) y) fields
  have sharp:=the_complete_true_angular_body_and_actual_original_stationary_action_of_either_mixed_end_pay_its_finite_all_parameter_all_time_sharp_metric_book_in_its_own_rindler_rooms H adm Qe qa qb qψ G κ T η kp tp ep (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2) pc D.P.zero period (fun p hp s ht y=>act₀ p (incl p hp) s (incl _ ht) y) fields
  refine ⟨continuous_id,injective_id,surjective_id,κ,T,a,η,G,X,ρ,kp,tp,gt,ae,ep,period,fields,pot,sharp,geom,fun _ _=>rfl,?_,physical,move⟩
  intro u v huv y
  exact pos u v ⟨⟨huv.1.1,huv.1.2.trans ed⟩,⟨huv.2.1,huv.2.2.trans ed⟩⟩ y
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_fully_attained_counted_terminal_packet_has_its_full_sharp_metric_family_in_the_identical_physical_double_normal_writer_and_true_zero_cut
#print axioms EMClassification.C30RSeatEnds.the_same_partly_missing_counted_terminal_packet_has_its_full_sharp_metric_family_in_the_identical_two_physical_arms_and_middle_with_its_true_zero_cut
