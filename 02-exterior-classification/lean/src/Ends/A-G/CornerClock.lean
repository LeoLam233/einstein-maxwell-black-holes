import C30RSeatEndsCornerNormalModel
import TOD6_OTHER_END_ACTUAL_C30R_EACH_TRUE_MARKED_CORNER_ITSELF_SUPPLIES_THE_MATERIAL_TWO_NORMAL_EXPONENTIAL_AND_BOTH_PHYSICAL_LOG_END_CLOCK_ESTIMATES_SIMULTANEOUSLY_AT_ALL_SMALL_BALANCED_RADII_AND_ALL_STATIONARY_TRANSLATES_R6
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
/-- Uniform physical dual-cone aperture and radial-clock control in the
actual positive two-foot exponential, at all balanced radii and all
stationary translates. This is not clock agreement between different ends. -/
def PhysicalCornerScaledClockPrices {H:ClassificationInput (M:=M) (S:=S)}
    {l:ActualS1OriginalLabel H} (A:H.ActualDoubleAxisMark l) : Prop :=

    let p:=l.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let E:=ℝ×ℝ×Y
    let J:=A.room.actualAngularLipImmersion
    let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (e∘(A.foot b).flow) (y,0) ((0,1):Y×ℝ)
    ∀ᶠ y:Y in 𝓝 0,∀ a b:Y→ℝ,ContDiffAt ℝ ∞ a y→ContDiffAt ℝ ∞ b y→0<a y→0<b y→
      ∀κ:ℝ,0<κ→∀D0:SpaceTimeModel≃L[ℝ]E,
      let z:E:=(0,0,y)
      let B:=fun w:E=>J w.2.2
      let V:=fun w:E=>chartBackward p (B w) (w.1 • (a w.2.2 • k true w.2.2)+w.2.1 • (b w.2.2 • k false w.2.2))
      let F:=fun w:E=>H.actualExpBase (B w,V w)
      ∃I:OpenPartialHomeomorph E SpaceTimeModel,z∈I.source ∧ I.symm (e (J y))=z ∧
        (∀w,I w=e (F w)) ∧ (∀ᶠ w in 𝓝 z,(∃g,H.Flight 1 (B w,V w) g) ∧ (e.symm (I w))=F w) ∧
        ∃c>0,∃C>0,∀ᶠ x:E in 𝓝 z,∀r:ℝ,0<r→x.1=r→x.2.1=r→∀s:ℝ,
          let q:=H.flow.eval s (F x)
          let U:=fun m:M=>(I.symm (e (H.flow.eval (-s) m))).1
          let W:=fun m:M=>(I.symm (e (H.flow.eval (-s) m))).2.1
          let tm:=fun m:M=>(Real.log (U m)-Real.log (W m))/(2*κ)+s
          let rd:=fun m:M=> -(Real.log (U m)+Real.log (W m))/2
          ∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            (∀v,L v=chartForward q q (H.framePush s (F x)
              (mfderiv 𝓘(ℝ,E) STModel (fun h:E=>F (x+h)) 0 (D0 v)))) ∧
            let T:=fderiv ℝ (actualGraphWriteOwnEndClock q L tm) 0
            let R:=fderiv ℝ (actualGraphWriteOwnEndClock q L rd) 0
            Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone q L ∧ ‖R‖≤C*‖T‖

theorem same_physical_original_corner_produces_both_uniform_log_clock_prices_for_its_actual_normal_coordinates
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(db:l.val.point∈H.HplusClosed∩H.HminusClosed) :
    ∃A:H.ActualDoubleAxisMark l.val,
      PhysicalCornerStationaryActionOn (edgeOf R.sectionSet) A ∧ RegularTwoNormalCornerMap A ∧
      PhysicalCornerScaledClockPrices A ∧ A.room.samePhysicalRegularMaximalSectionMarkedFaceRead A.side := by
  obtain ⟨A,action,exp,flux⟩:=same_actual_corner_mark_has_stationary_incidence_two_normal_chart_and_four_face_traces R l db
  exact ⟨A,action,exp,A.both_of_the_own_material_normal_feet_of_a_true_corner_supply_the_uniform_scaled_clock_prices_at_all_nearby_balanced_events_and_all_real_stationary_translates,flux⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.same_physical_original_corner_produces_both_uniform_log_clock_prices_for_its_actual_normal_coordinates
