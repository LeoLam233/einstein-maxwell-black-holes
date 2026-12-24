import TOD4_S1_ACTUAL_ORIGINAL_EVENT_COMPACT_WIDER_CLOCK_BEFORE_CUTOFF

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- One physical native comparison room: the genuinely open ambient
box lies in the absolutely compact auxiliary chart and remains
inside the radius of its original frozen positive dual clock. -/
structure ActualS1OriginalFrozenClockRoom
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (p : M) where
  O : Set SpaceTimeModel
  Oo : IsOpen O
  Ot : O⊆(extChartAt STModel p).target
  P : Set M
  Po : IsOpen P
  pP : p∈P
  Ps : P⊆(extChartAt STModel p).source
  K : Set SpaceTimeModel
  Kc : IsCompact K
  KO : K⊆O
  ell : SpaceTimeModel→L[ℝ]ℝ
  ε : ℝ
  ε0 : 0<ε
  inside : MapsTo (extChartAt STModel p) P (K∩ball (extChartAt STModel p p) (ε/2))
  native : ChartCone (coordTensor H.g p) O (writtenTime H.timeDirection p)
  widerObserver : ChartCone (coordTensor H.g p) O (writtenTime V p)
  future : ∀ y∈O,FutureTimelike H.g H.timeDirection ((extChartAt STModel p).symm y)
    (V ((extChartAt STModel p).symm y))
  auxiliary : ContinuousOn (H.originalAuxiliaryNullMetric V p) O
  a : ℝ
  b : ℝ
  a0 : 0<a
  b0 : 0<b
  quad : ∀ y∈K,∀ u : SpaceTimeModel,
    a*‖u‖^2≤H.originalAuxiliaryNullMetric V p y u u ∧ H.originalAuxiliaryNullMetric V p y u u≤b*‖u‖^2
  clock : ∀ y∈ball (extChartAt STModel p p) ε,∀ u,
    ‖u‖=1→chartB (coordTensor H.g p) y u u≤ε→
    chartB (coordTensor H.g p) y u (writtenTime V p y)≤0→ε<ell u

theorem ClassificationInput.actualS1_original_frozen_clock_room_at_same_event
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (p : M)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (F : FutureTimelike H.g H.timeDirection p (V p)) :
    Nonempty (ActualS1OriginalFrozenClockRoom H V p) := by
  obtain ⟨O,P,K,ell,ε,a,b,Oo,Ot,_zO,Po,pP,Ps,Kc,KO,inside,native,
    widerObserver,future,auxiliary,a0,b0,ε0,quad,clock⟩ :=
    H.actualS1_original_event_has_compact_native_chart_clock_for_cutoff V p VS F
  exact ⟨⟨O,Oo,Ot,P,Po,pP,Ps,K,Kc,KO,ell,ε,ε0,inside,native,widerObserver,
    future,auxiliary,a,b,a0,b0,quad,clock⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_frozen_clock_room_at_same_event

