import C30RSeatEndsTheLiteralFourTerminalModelsOfOneCountedPhysicalExteriorAsReadInTheActualClockAndTheTrueZeroEventsGivenToItsGlobalTimeR2

namespace EMClassification.Tod4
open Set Function C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- The angular period belongs to the original P of the very same
marked clock. In the opposite ordinary orientation the negative
period is converted by the actual group law, with no new orbit
label. Both mixed physical packets record this same P directly. -/
theorem c30rTod5_the_actual_old_matched_terminal_book_already_pays_a_strict_positive_period_of_its_same_original_angular_action
    (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R i)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×↥i.val))(time:M→ℝ)(zero:ℝ→↥i.val→M)
    (read:OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R F i D e time zero):
    ∃T>0,∀y,D.P.eval T y=y:=by
  rcases read with ordinary|mixed
  · obtain ⟨up,_,T,Tp,per,ch,κ,u,Vg,n,model,_⟩:=ordinary
    have pair:∀y:↥i.val,D.P.eval (orientedStationaryTime up T) y=y:=by
      intro y
      apply Subtype.ext
      have t:orientedStationaryTime up (orientedStationaryTime up T)=T:=by cases up <;> simp [orientedStationaryTime]
      exact ((model.2.2.1 (orientedStationaryTime up T) y).trans (congrArg (fun x=>F x y.val) t)).trans (per y.val y.property)
    refine ⟨T,Tp,?_⟩
    cases up
    · intro y
      have neg:D.P.eval (-T) y=y:=by simpa [orientedStationaryTime] using pair y
      calc
        D.P.eval T y=D.P.eval T (D.P.eval (-T) y):=congrArg (D.P.eval T) neg.symm
        _=D.P.eval (T+ -T) y:=(D.P.add _ _ _).symm
        _=y:=by rw [add_neg_cancel,D.P.zero]
    · simpa [orientedStationaryTime] using pair
  · obtain ⟨_,_,_,_,_,_,_,_,_,kind⟩:=mixed
    rcases kind with full|partialData
    · obtain ⟨_,_,_,room⟩:=full
      obtain ⟨_,_,_,_,T,_,_,_,_,_,_,tp,_,_,_,period,_⟩:=room
      exact ⟨T,tp,period⟩
    · obtain ⟨_,_,room⟩:=partialData
      obtain ⟨_,_,_,_,T,_,_,_,_,_,_,tp,_,_,_,period,_⟩:=room
      exact ⟨T,tp,period⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_matched_terminal_book_already_pays_a_strict_positive_period_of_its_same_original_angular_action
