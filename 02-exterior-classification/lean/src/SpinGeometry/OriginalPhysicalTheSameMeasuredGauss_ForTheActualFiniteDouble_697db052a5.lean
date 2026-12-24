import C30RSeatSpin.OriginalPhysicalTheSamePositiveHalfSpinUsesItsTrueCoframeAndAlignsOnlyTheUnwrittenCoordinatesForTheDoubledDiracCut
import C30RSeatSpin.OriginalPhysicalTheSameMarkedSpinAtlasHasItsOneOriginalHandThroughoutEveryEntireConnectedChartTarget

/-! The positive Spin of the measured Gauss book is defined by its true
chart values. The finite double's literal coordinate functions may
use a total representative, without assigning another orientation or
altering the original Spin bundle, its gradients, or its ADM frame. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

theorem the_actual_Gauss_Spin_and_its_uncut_ADM_frame_keep_their_physical_values_while_extending_only_the_coframe_off_its_chart_targets
    {Q : Type*} [TopologicalSpace Q] (C : ActualSpatialMetricAtlas Q)
    (o : RestActualSpatialClosedOrientedTwo C) (F : ActualC30RMarkedSpinLift C)
    (mark : Q→ℝ)
    (sc : ∀q,SimplyConnectedSpace (C.chart q).source)
    (hand : ∀q,o.sign q (C.chart q q)=mark q)
    (physical : ∀q y,y∈(C.chart q).target→
      F.coframe q y=actualPhysicalOrientedSpinCoframe (mark q) (C.metric q y))
    (k : OpenPartialHomeomorph Q SpaceModel)
    (K : ActualGenuineWholeTailSpinFrame F k) :
    ∃ (G : ActualC30RMarkedSpinLift C) (L : ActualGenuineWholeTailSpinFrame G k),
      (∀q y,G.coframe q y=actualPhysicalOrientedSpinCoframe (o.sign q y) (C.metric q y)) ∧
      (∀q y,y∈(C.chart q).target→G.coframe q y=F.coframe q y) ∧
      G.lift=F.lift ∧ L.Q=K.Q ∧
      ∀q (a:SpaceModel→ℝ) y,y∈(C.chart q).target→
        G.nativeScalarGradient q a y=F.nativeScalarGradient q a y := by
  let frame (q : Q) (y : SpaceModel) :=
    actualPhysicalOrientedSpinCoframe (o.sign q y) (C.metric q y)
  have agree (q : Q) (y : SpaceModel) (hy : y∈(C.chart q).target) :
      frame q y=F.coframe q y := by
    unfold frame
    rw [the_original_locally_constant_chart_hand_is_its_literal_centre_mark_throughout_the_same_connected_target
      o sc q y hy,hand q]
    exact (physical q y hy).symm
  let G : ActualC30RMarkedSpinLift C := {
    coframe:=frame
    coframeMetric:=by
      intro p y hy
      rw [agree _ _ hy]
      exact F.coframeMetric p y hy
    coframeSmooth:=by
      intro p i j
      exact (F.coframeSmooth p i j).congr fun y hy=>
        congrArg (fun B : SpinRealMatrix=>B i j) (agree p y hy)
    lift:=F.lift
    unit:=F.unit
    identity:=F.identity
    reverse:=F.reverse
    cocycle:=F.cocycle
    physical:=by
      intro p q x hp hq
      rw [agree q _ ((C.chart q).map_source hq),agree p _ ((C.chart p).map_source hp)]
      exact F.physical p q x hp hq
    smoothScalar:=F.smoothScalar
    smoothVector:=F.smoothVector }
  obtain ⟨L,hL⟩ :=
    the_same_actual_marked_adm_tail_quaternion_frame_is_preserved_by_changing_only_unwritten_coframe_representatives F G agree rfl k K
  refine ⟨G,L,fun _ _=>rfl,agree,rfl,hL,?_⟩
  intro q a y hy
  unfold ActualC30RMarkedSpinLift.nativeScalarGradient
  change (∑ i,(fderiv ℝ a y (endUnitAxis i)) • actualMarkedFrameRow (frame q y) i)=_
  rw [agree q y hy]

#print axioms the_actual_Gauss_Spin_and_its_uncut_ADM_frame_keep_their_physical_values_while_extending_only_the_coframe_off_its_chart_targets
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
