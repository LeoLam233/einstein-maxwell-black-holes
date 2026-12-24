import TOD4_TOD5_S1_ACTUAL_SAME_SEPARATED_TEMPORAL_SCALAR_PAYS_ONE_COVARIANT_NORMALIZED_VERTICAL_IN_ALL_REAL_INVERSE_CHARTS
import TOD4_TOD5_S1_ACTUAL_ACTUAL_NATIVE_INVERTIBLE_JET_OF_THE_THICKENED_PROJECTION_PAYS_A_REAL_PHYSICAL_LOCAL_INVERSE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A true normalized derivative on the separated thickening
can be read in the other original physical chart through the
same original source point. Both derivatives are for the same
curve and scalar time and keep the same genuine label. -/
theorem ClassificationInput.actualS1_normalized_vertical_arc_derivative_is_native_chart_independent_at_same_source
    (H : ClassificationInput (M:=M) (S:=S))
    (π : X→M) (πC : Continuous π) (τ : X→ℝ) (V : (y : M)→TVec y)
    (A B : OpenPartialHomeomorph X M) (Aπ : EqOn π A A.source) (Bπ : EqOn π B B.source)
    (p q : M) (c : ℝ→X) (t : ℝ) (C : ContinuousAt c t)
    (S : c t∈A.source∩B.source)
    (P : π (c t)∈(extChartAt STModel p).source)
    (Q : π (c t)∈(extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    let z := e (π (c t))
    let w := f (π (c t))
    let a := τ∘A.symm∘e.symm
    let b := τ∘B.symm∘f.symm
    let u := writtenTime V p z
    let v := writtenTime V q w
    DifferentiableAt ℝ b w →
    HasDerivAt (e∘π∘c) ((fderiv ℝ a z u)⁻¹•u) t →
    HasDerivAt (f∘π∘c) ((fderiv ℝ b w v)⁻¹•v) t := by
  intro e f z w a b u v bD d
  let r := H.rechart p q
  have rw' : r z=w := H.rechart_val P q
  have rD : DifferentiableAt ℝ r z := by
    apply (H.actual_rechart_smooth_on_original_overlap p q (e.map_source P) ?_).differentiableAt (by simp)
    rwa [e.left_inv P]
  have E₁ : u=chartForward p (π (c t)) (V (π (c t))) := by
    change chartForward p (e.symm (e (π (c t)))) (V (e.symm (e (π (c t)))))=_
    rw [e.left_inv P]
  have E₂ : v=chartForward q (π (c t)) (V (π (c t))) := by
    change chartForward q (f.symm (f (π (c t)))) (V (f.symm (f (π (c t)))))=_
    rw [f.left_inv Q]
  have J := (H.actualS1_same_source_temporal_normalization_is_one_original_physical_vertical
    π τ V A B (c t) S Aπ Bπ p q P Q bD).2
  have L : fderiv ℝ r z ((fderiv ℝ a z u)⁻¹•u)=(fderiv ℝ b w v)⁻¹•v := by
    rw [E₁,E₂]
    exact J
  have D := rD.hasFDerivAt.comp_hasDerivAt t d
  have ev : (f∘π∘c)=ᶠ[𝓝 t] r∘e∘π∘c := by
    filter_upwards [(πC.continuousAt.comp C).tendsto.eventually ((isOpen_extChartAt_source p).eventually_mem P)] with s H'
    exact (H.rechart_val H' q).symm
  exact L ▸ D.congr_of_eventuallyEq (by simpa only [Function.comp_assoc] using ev)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_normalized_vertical_arc_derivative_is_native_chart_independent_at_same_source

