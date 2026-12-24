import TOD4_S1_ACTUAL_SAME_WIDER_UNIT_PHASE_TRUE_NATIVE_RECHART_R2
import TOD4_S1_ACTUAL_WIDENED_ARCLENGTH_SAME_PHYSICAL_UNIT_TIMELIKE_PIECE

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1050000 in
/-- The original coordinate regular arc determines a literal native
physical arc with the same unit derivative and signs in every
receiving chart where that arc is really present. -/
theorem ClassificationInput.actualS1_same_written_wider_unit_jet_lifts_to_physical_native_leg
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p : M) (a : ℝ→SpaceTimeModel) (t : ℝ) (u : SpaceTimeModel) (ε : ℝ)
    (X : a t∈(extChartAt STModel p).target)
    (D : HasDerivAt a u t) (U : H.originalAuxiliaryNullMetric V p (a t) u u=1)
    (F : let B := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (a t)) (writtenTime V p (a t)) ε
      B u u<0 ∧ B u (writtenTime V p (a t))<0) :
    let c := (extChartAt STModel p).symm∘a
    ContinuousAt c t ∧
    ∀ q,c t∈(extChartAt STModel q).source→
      let b := (extChartAt STModel q)∘c
      ∃ v,HasDerivAt b v t ∧ H.originalAuxiliaryNullMetric V q (b t) v v=1 ∧
        let S := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g q) (b t)) (writtenTime V q (b t)) ε
        S v v<0 ∧ S v (writtenTime V q (b t))<0 := by
  intro c
  let e := extChartAt STModel p
  have Ca := D.continuousAt
  have C : ContinuousAt c t :=
    ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds X)).comp Ca
  have same : (e∘c)=ᶠ[𝓝 t]a :=
    (Ca.eventually ((isOpen_extChartAt_target p).mem_nhds X)).mono
      (fun s S=>e.right_inv S)
  have DD : HasDerivAt (e∘c) u t := D.congr_of_eventuallyEq same
  have h : (e∘c) t=a t := same.eq_of_nhds
  have U' : H.originalAuxiliaryNullMetric V p ((e∘c) t) u u=1 := h.symm ▸ U
  have FX := F
  change (let B := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (a t)) (writtenTime V p (a t)) ε
      B u u<0 ∧ B u (writtenTime V p (a t))<0) at FX
  rw [←h] at FX
  exact ⟨C,fun q Q=>H.actualS1_same_native_wider_unit_arc_velocity_recharts V p q c t ε C
    (e.map_target X) Q u DD U' FX.1 FX.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_written_wider_unit_jet_lifts_to_physical_native_leg

