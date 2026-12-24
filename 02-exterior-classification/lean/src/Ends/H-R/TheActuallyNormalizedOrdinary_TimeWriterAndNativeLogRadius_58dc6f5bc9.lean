import C30RSeatEndsEveryOriginalOrdinaryAngularComponentHasOneTrueNormalizedPhysicalGeneratorAndAllOfItsOwnSameChartEinsteinMaxwellJetsAtEveryMaterialTimeAndEitherSurfaceGravityR2
import C30RSeatEndsTheSameOriginalOrdinaryMaterialCutMayBeRegisteredForCountingWithItsChosenPhysicalGeneratorClockItsOwnTransverseExponentialAndEveryRetainedPhysicalPrice
import C30RSeatEndsTheGenuinePurePhysicalReferencesOfBothTimeOrientationsAreFullyPaidInputsToTheOriginalGlobalStokesCountEvenForSpacelikeStationaryMotionR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]



def ActualNativeCofinalNormalizedChargedGaussianModel
  {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
  (F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)(up:Bool)(period:ℝ)
  (ch:ChartedSpace (ℝ×ℝ) ↥c.val)(P:StationaryFlow ↥c.val)(u:↥c.val→ℝ)
  (V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ):Prop:=
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
      letI :ChartedSpace (ℝ×ℝ) C:=ch
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      let Λ:=fun (r:ℝ)(w:ℝ×C)=>(V w,r • N w)
      let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (Λ r w)
      (∀y:C,let e:=chartAt (ℝ×ℝ) y;let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
        ∃O:Set (ℝ×ℝ),IsOpen O ∧ e y∈O ∧ O⊆e.target ∧ ∃d>0,
          OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ period (orientedStationaryTime up period) d O ∧
          ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H X κ d O ∧
          ∀r∈Ioo (0:ℝ) d,∀z∈O,∀t:ℝ,X (r,t,z)∈H.outside) ∧
      IsManifold I ∞ C ∧ (∀s (y:C),(P.eval s y).val=F (orientedStationaryTime up s) y.val) ∧
      (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧ (∀w,V w∈Q.Hplus) ∧ ContMDiff I RModel ∞ u ∧ (∃B:ℝ,∀y,|u y|≤B) ∧
      (∀y,V (u y,y)=q y) ∧ ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧
      ContMDiff A STModel ∞ V ∧ (∀w,Injective (D w)) ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      (∀y a,a≠0→0<H.actualOrdinarySectionForm q y a a) ∧
      (∀w,Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0) ∧
      (∀w,Q.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,Q.g (V w) (D w (0,a)) (N w)=0) ∧ Q.g (V w) (N w) (N w)=0) ∧
      (∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2))) ∧
      (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
      (∃ε>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,
        (∀r w,(j r w).val=J r.val w) ∧
        (∀r t w,(j r (w.1+t,P.eval t w.2)).val=H.flow.eval (orientedStationaryTime up t) (j r w).val) ∧
        let b:=fun z:↥(Ioo (0:ℝ) ε)×C=>H.actualOrbitProjection (j z.1 (0,z.2))
        ∀h:↥(Ioo (0:ℝ) ε)×C→ℝ,∀z,H.actualOrbitProjection (j z.1 (h z,z.2))=b (z.1,P.eval (-(h z)) z.2)) ∧
      ∃δ>0,∀r∈Ioo (-δ) δ,∀w:ℝ×C,Q.Flight 1 (Λ r w) (Q.actualExpPhase (Λ r w)) ∧
        (∀s,J r (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w)) ∧
        velocity (fun s:ℝ=>J r (w.1+s,P.eval s w.2)) 0=Q.T (J r w) ∧
        ∀s,∀a b:TVec (J r w),
          let L:=mfderiv STModel STModel (Q.flow.eval s) (J r w)
          Q.g (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.g (J r w) a b ∧
          Q.F (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.F (J r w) a b

theorem the_actual_constant_gravity_Gaussian_reference_is_itself_a_fully_paid_counting_packet_on_the_same_original_component_and_its_inverse_reads_the_same_zero_time_normalized_exponential
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)) (period:ℝ)(pp:0<period)(fix:∀x∈c.val,F period x=x):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace (ℝ×ℝ) C)(κ:ℝ)
      (u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      letI :ChartedSpace (ℝ×ℝ) C:=ch
      let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
      ActualNativeCofinalNormalizedChargedGaussianModel R F c up period ch D.P u V N κ ∧
      OriginalSameNativeOrdinarySourcePacket R c up D ∧
      (∃a>0,a≤D.use ∧ ∀r:↥(Ioo (0:ℝ) D.a),r.val<a→actualPositiveMaterialPricesForTheNormalizedSection R D r) ∧
      (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J x.1.val (0,x.2)∈H.outside,
          D.b x=H.actualOrbitProjection ⟨J x.1.val (0,x.2),hx⟩) ∧
      (∀x:↥(Ioo (0:ℝ) D.a)×C,(D.g x).val=J x.1.val (D.h (x.1.val,x.2),x.2)) ∧
      ∃d>0,∀r∈Ioo (-d) d,∀y:C,let L:=fun z:ℝ×(ℝ×C)=>J z.1 z.2
        let I4:=RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))
        ∃U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
          (r,0,y)∈U.source ∧ EqOn L U U.source ∧
          ∀z∈U.source,ContMDiffAt I4 STModel ∞ L z ∧ ContMDiffAt STModel I4 ∞ U.symm (L z):=by
  classical
  intro C Q q
  let keep:=fun (ch:ChartedSpace (ℝ×ℝ) ↥C) (P:StationaryFlow ↥C) (u:↥C→ℝ)
    (V:ℝ×↥C→M)(N:(w:ℝ×↥C)→TVec (V w))=>
      ∃κ:ℝ,ActualNativeCofinalNormalizedChargedGaussianModel R F c up period ch P u V N κ
  have start:∃ch P u V N,keep ch P u V N ∧ OriginalPhysicalOrdinaryTubeForItsRegisteredReference R c up ch P u V N:=by
    obtain ⟨ch,P,κ,u,V,N,data⟩:=the_original_counted_ordinary_clock_pays_the_normalized_physical_electrovac_data_and_all_orders_on_its_same_signed_generator_at_every_actual_angle R dyn c up ord period pp fix
    have preserved:keep ch P u V N:=⟨κ,data⟩
    obtain ⟨jets,man,account,room,onAxis,us,ub,edge,ps,vs,rank,metric,pos,fut,normal,motion,side,half,flight⟩:=data
    exact ⟨ch,P,u,V,N,preserved,man,us,ub,edge,ps,vs,rank,metric,pos,fut,normal,motion,side,half⟩
  obtain ⟨D,ch,u,V,N,ε,preserve,packet⟩:=a_specified_ordinary_material_tube_with_its_retained_prices_produces_a_counting_reference_on_that_same_clock_and_exponential_with_all_original_separated_ownership R c up ord keep start
  have paid:OriginalSameNativeOrdinarySourcePacket R c up D:=⟨ch,u,V,N,ε,packet⟩
  obtain ⟨κ,owned⟩:=preserve
  obtain ⟨ep,de,man,ps,us,vs,initial,reference,recut,into,shift,signed,more⟩:=packet
  exact ⟨D,ch,κ,u,V,N,owned,paid,the_same_genuine_ordinary_end_of_either_time_orientation_actually_produces_one_fully_paid_positive_radius_reader_on_every_smaller_strip_for_the_original_global_branch_integral R c up ord D paid,reference,recut,signed⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_constant_gravity_Gaussian_reference_is_itself_a_fully_paid_counting_packet_on_the_same_original_component_and_its_inverse_reads_the_same_zero_time_normalized_exponential
