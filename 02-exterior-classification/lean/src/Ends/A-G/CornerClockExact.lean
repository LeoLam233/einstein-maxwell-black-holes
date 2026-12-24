import C30RSeatEndsCornerClock
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
/-- The adjacent translated readers have exactly the same radial height
and their local time readings differ by exactly the group parameter.
The estimates and identities are for the very same normal inverse map. -/
def ExactTranslatedClockInThePhysicalCorner {H:ClassificationInput (M:=M) (S:=S)}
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
          tm q=s ∧ rd q= -Real.log r ∧
          (∀h:ℝ,∀m:M,
            let Uh:=(I.symm (e (H.flow.eval (-(s+h)) (H.flow.eval h m)))).1
            let Wh:=(I.symm (e (H.flow.eval (-(s+h)) (H.flow.eval h m)))).2.1
            (Real.log Uh-Real.log Wh)/(2*κ)+(s+h)=tm m+h ∧
              -(Real.log Uh+Real.log Wh)/2=rd m) ∧
          ∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            (∀v,L v=chartForward q q (H.framePush s (F x)
              (mfderiv 𝓘(ℝ,E) STModel (fun h:E=>F (x+h)) 0 (D0 v)))) ∧
            let T:=fderiv ℝ (actualGraphWriteOwnEndClock q L tm) 0
            let R:=fderiv ℝ (actualGraphWriteOwnEndClock q L rd) 0
            Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone q L ∧ ‖R‖≤C*‖T‖

theorem physical_corner_uniform_clocks_read_the_true_balanced_radius_and_stationary_parameter_exactly
    {H:ClassificationInput (M:=M) (S:=S)} {l:ActualS1OriginalLabel H} (A:H.ActualDoubleAxisMark l)
    (real:PhysicalCornerScaledClockPrices A) : ExactTranslatedClockInThePhysicalCorner A := by
  unfold ExactTranslatedClockInThePhysicalCorner
  unfold PhysicalCornerScaledClockPrices at real
  intro p e Y E J k
  filter_upwards [real] with y h
  intro a b ca cb pa pb κ kp D z B V F
  obtain ⟨I,iz,lip,phys,fl,c,cp,C,Cp,est⟩:=h a b ca cb pa pb κ kp D
  refine ⟨I,iz,lip,phys,fl,c,cp,C,Cp,?_⟩
  filter_upwards [est,I.open_source.mem_nhds iz] with x paid ix
  intro r rp ra rb s q U W tm rd
  have cycle(h t:ℝ)(m:M):H.flow.eval (-(t+h)) (H.flow.eval h m)=H.flow.eval (-t) m:=by
    rw [←H.flow.add]; congr 1;ring
  have undo:H.flow.eval (-s) q=F x:=by change H.flow.eval (-s) (H.flow.eval s (F x))=_;rw [←H.flow.add,neg_add_cancel,H.flow.zero]
  have val:I.symm (e (F x))=x:=by rw [←phys x];exact I.left_inv ix
  have ur:U q=r:=(congrArg (fun m:M=>(I.symm (e m)).1) undo).trans ((congrArg (fun v:E=>v.1) val).trans ra)
  have wr:W q=r:=(congrArg (fun m:M=>(I.symm (e m)).2.1) undo).trans ((congrArg (fun v:E=>v.2.1) val).trans rb)
  refine ⟨?_,?_,?_,paid r rp ra rb s⟩
  · change (Real.log (U q)-Real.log (W q))/(2*κ)+s=s
    rw [ur,wr,sub_self,zero_div,zero_add]
  · change -(Real.log (U q)+Real.log (W q))/2= -Real.log r
    rw [ur,wr];ring
  · intro h m
    dsimp only
    rw [cycle]
    change (Real.log (U m)-Real.log (W m))/(2*κ)+(s+h)=
        (Real.log (U m)-Real.log (W m))/(2*κ)+s+h ∧
      -(Real.log (U m)+Real.log (W m))/2= -(Real.log (U m)+Real.log (W m))/2
    exact ⟨(add_assoc _ _ _).symm,rfl⟩

theorem one_and_the_same_original_corner_mark_has_exact_transported_time_and_radius_readings_its_two_normal_model_and_four_physical_traces
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(db:l.val.point∈H.HplusClosed∩H.HminusClosed) :
    ∃A:H.ActualDoubleAxisMark l.val,
      PhysicalCornerStationaryActionOn (edgeOf R.sectionSet) A ∧ RegularTwoNormalCornerMap A ∧
      ExactTranslatedClockInThePhysicalCorner A ∧ A.room.samePhysicalRegularMaximalSectionMarkedFaceRead A.side := by
  obtain ⟨A,grp,norm,clock,trace⟩:=same_physical_original_corner_produces_both_uniform_log_clock_prices_for_its_actual_normal_coordinates R l db
  exact ⟨A,grp,norm,physical_corner_uniform_clocks_read_the_true_balanced_radius_and_stationary_parameter_exactly A clock,trace⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_and_the_same_original_corner_mark_has_exact_transported_time_and_radius_readings_its_two_normal_model_and_four_physical_traces
