import TOD4_S1_ACTUAL_ROUGH_CURVE_TRUE_AUXILIARY_SPEED_RECHART
import TOD4_S1_ACTUAL_TEMPORAL_WIDENED_OBSERVER_CONES_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The same widened family is a true physical two-tensor on all
overlapping charts: both the original metric and the same smooth
observer's auxiliary form transform by the true derivative. -/
theorem ClassificationInput.actualS1_same_original_observer_widening_recharts_both_slots
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p q y : M) (P : y∈(extChartAt STModel p).source) (Q : y∈(extChartAt STModel q).source)
    (ε : ℝ) (u v : SpaceTimeModel) :
    let x := extChartAt STModel p y
    let z := extChartAt STModel q y
    let f := H.rechart p q
    let J := fderiv ℝ f x
    let B := fun p z=>Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) z) (writtenTime V p z) ε
    B q z (J u) (J v)=B p x u v ∧
      J (writtenTime V p x)=writtenTime V q z := by
  intro x z f J B
  have A : f x=z := H.rechart_val P q
  have I := H.rechart_iso P Q
  have D := H.original_auxiliary_null_metric_rechart V p q y P Q u v
  have R := I.pair u v
  change chartB (coordTensor H.g q) (f x) (J u) (J v)=chartB (coordTensor H.g p) x u v at R
  change H.originalAuxiliaryNullMetric V q (f x) (J u) (J v)=H.originalAuxiliaryNullMetric V p x u v at D
  rw [A] at R D
  constructor
  · change (chartB (coordTensor H.g q) z - ε • H.originalAuxiliaryNullMetric V q z) (J u) (J v) =
      (chartB (coordTensor H.g p) x - ε • H.originalAuxiliaryNullMetric V p x) u v
    simp only [sub_apply,_root_.smul_apply,smul_eq_mul,R,D]
  · have P₀ : writtenTime V p x=chartForward p y (V y) := by
      change chartForward p ((extChartAt STModel p).symm (extChartAt STModel p y))
        (V ((extChartAt STModel p).symm (extChartAt STModel p y)))=_
      rw [(extChartAt STModel p).left_inv P]
    have Q₀ : writtenTime V q z=chartForward q y (V y) := by
      change chartForward q ((extChartAt STModel q).symm (extChartAt STModel q y))
        (V ((extChartAt STModel q).symm (extChartAt STModel q y)))=_
      rw [(extChartAt STModel q).left_inv Q]
    rw [P₀,Q₀]
    exact H.rechart_deriv P Q (V y)

/-- Both the actual unit pace and the original widened orientation of
the same approximating curve transfer to each receiving native
chart, with no additional speed choice or compatibility assertion. -/
theorem ClassificationInput.actualS1_same_native_wider_unit_arc_velocity_recharts
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p q : M) (γ : ℝ→M) (t ε : ℝ) (C : ContinuousAt γ t)
    (P : γ t∈(extChartAt STModel p).source) (Q : γ t∈(extChartAt STModel q).source)
    (u : SpaceTimeModel) :
    let b := (extChartAt STModel p)∘γ
    let c := (extChartAt STModel q)∘γ
    let B := fun p z=>Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) z) (writtenTime V p z) ε
    HasDerivAt b u t → H.originalAuxiliaryNullMetric V p (b t) u u=1 →
      B p (b t) u u<0 → B p (b t) u (writtenTime V p (b t))<0 →
      ∃ w,HasDerivAt c w t ∧ H.originalAuxiliaryNullMetric V q (c t) w w=1 ∧
        B q (c t) w w<0 ∧ B q (c t) w (writtenTime V q (c t))<0 := by
  intro b c B D U F T
  let f := H.rechart p q
  let J := fderiv ℝ f (b t)
  let w := J u
  have G := (H.actualS1_same_rough_physical_curve_aux_speed_rechart V p q γ t C P Q D.differentiableAt).1
  rw [show deriv b t=u from D.deriv] at G
  refine ⟨w,G,?_,?_,?_⟩
  · have D := H.original_auxiliary_null_metric_rechart V p q (γ t) P Q u u
    have E : f (b t)=c t := H.rechart_val P q
    change H.originalAuxiliaryNullMetric V q (f (b t)) w w=H.originalAuxiliaryNullMetric V p (b t) u u at D
    rwa [E,U] at D
  · have K := (H.actualS1_same_original_observer_widening_recharts_both_slots V p q (γ t) P Q ε u u).1
    exact lt_of_eq_of_lt K F
  · obtain ⟨K,E⟩ := H.actualS1_same_original_observer_widening_recharts_both_slots V p q (γ t) P Q ε
      u (writtenTime V p (b t))
    change B q (c t) w (J (writtenTime V p (b t)))=B p (b t) u (writtenTime V p (b t)) at K
    rw [show J (writtenTime V p (b t))=writtenTime V q (c t) from E] at K
    exact lt_of_eq_of_lt K T

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_original_observer_widening_recharts_both_slots
#print axioms EMClassification.ClassificationInput.actualS1_same_native_wider_unit_arc_velocity_recharts
