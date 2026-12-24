import TOD4_S1_ACTUAL_WIDENED_FINITE_WORD_NATIVE_LENGTH_RECEIPT_R2
import TOD4_S1_ACTUAL_TEMPORAL_WIDENED_OBSERVER_CONES_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Increasing a nonnegative aperture only changes the two cone
inequalities. All actual end events, each jet and the original
auxiliary parametrization remain exactly the same. -/
def ActualS1WidenedFiniteUnitWord.sameWordWiderAperture
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x}
    {K : Set M} {a b : ℝ} (W : ActualS1WidenedFiniteUnitWord H V a K)
    (a0 : 0≤a) (ab : a≤b) (KT : ∀ x∈K,H.g x (V x) (V x)<0) :
    ActualS1WidenedFiniteUnitWord H V b K := by
  refine ⟨W.n,W.t,W.mono,W.t0,W.curve,W.inside,fun j J=>?_⟩
  obtain ⟨c,E,C⟩ := W.leg j J
  refine ⟨c,E,fun s S=>⟨(C s S).1,fun p P=>?_⟩⟩
  let y := c s
  let X := extChartAt STModel p y
  let B := chartB (coordTensor H.g p) X
  let Y := writtenTime V p X
  have T : s∈Icc (0:ℝ) (W.t W.n) := by
    refine ⟨?_,S.2.trans (W.mono (Nat.succ_le_of_lt J))⟩
    rw [←W.t0]
    exact (W.mono (Nat.zero_le j)).trans S.1
  have yK : y∈K := by
    rw [show y=W.curve s from E S]
    exact W.inside T
  have vW : Y=chartForward p y (V y) := by
    change chartForward p ((extChartAt STModel p).symm (extChartAt STModel p y))
      (V ((extChartAt STModel p).symm (extChartAt STModel p y)))=_
    rw [(extChartAt STModel p).left_inv P]
  have neg : B Y Y<0 := by
    rw [vW]
    exact (H.chartPair p P (V y) (V y)).trans_lt (KT y yK)
  obtain ⟨u,D,U,F,G⟩ := (C s S).2 p P
  have U' : horizon_auxiliary_observer_form B Y u u=1 := U
  have L := Tod4.actualS1_widened_cones_nested_on_same_auxiliary_support B Y u a b ab
    (show 0≤horizon_auxiliary_observer_form B Y u u by rw [U']; norm_num)
  have Sym : ∀ v w,B v w=B w v := chartB_symm H.g H.lorentz p X
  have P₁ := (Tod4.actualS1_widened_observer_preserves_same_future_sign B Sym Y u neg a a0).2.mp G
  have P₂ := (Tod4.actualS1_widened_observer_preserves_same_future_sign B Sym Y u neg b (a0.trans ab)).2.mpr P₁
  exact ⟨u,D,U,L.trans_lt F,P₂⟩

end
end EMClassification
#print axioms EMClassification.ActualS1WidenedFiniteUnitWord.sameWordWiderAperture
