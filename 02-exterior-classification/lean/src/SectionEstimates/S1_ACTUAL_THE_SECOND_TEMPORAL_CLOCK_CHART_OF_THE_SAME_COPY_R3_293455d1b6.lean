import TOD4_TOD5_S1_ACTUAL_THE_SECOND_AUXILIARY_UNIT_CLOCK_MARGIN_READS_IN_THE_SAME_TRUE_NONLINEAR_TEMPORAL_PRODUCT
import TOD4_S1_ACTUAL_GLOBAL_AUXILIARY_METRIC_TRUE_WRITTEN_ISOMETRY
namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 7000000 in
/-- The signed second clock was constructed in its own physical
ambient chart. Its auxiliary-unit margin is invariant under
the true original chart change, so it applies to the genuine
vertical product of a different receiving chart without
identifying the two chart origins or choosing a new clock. -/
theorem actualS1_the_same_original_second_clock_has_its_true_physical_product_margin_across_any_original_ambient_rechart
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p q y : M) (py : y∈(extChartAt STModel p).source) (qy : y∈(extChartAt STModel q).source)
    (F : (ℝ×E)→SpaceTimeModel) (z₀ : ℝ×E) (Fz : F z₀=extChartAt STModel p y)
    (FD : DifferentiableAt ℝ F z₀) (τ : SpaceTimeModel→ℝ)
    (τD : DifferentiableAt ℝ τ (extChartAt STModel q y))
    (c b : ℝ) (c₀ : 0<c) (b₀ : 0<b) :
    let z := F z₀
    let s := extChartAt STModel q y
    let f := H.rechart p q
    let g := chartB (coordTensor H.g p) z
    let a := chartB (H.actualS1AuxiliaryWrittenMetric V p) z
    let h := chartB (coordTensor H.g q) s
    let A := chartB (H.actualS1AuxiliaryWrittenMetric V q) s
    let n := writtenTime V p z
    let N := writtenTime V q s
    let J := fderiv ℝ F z₀
    (∀ v,c*‖v‖^2≤a v v) →
    (∀ v,b*‖v‖≤‖J v‖) →
    (∀ u,A u u=1→h u u≤0→h u N≤0→(1/2:ℝ)≤fderiv ℝ τ s u) →
    ∀ v : ℝ×E,g (J v) (J v)≤0→g (J v) n≤0→
      (Real.sqrt c*b/2)*‖v‖≤fderiv ℝ ((τ∘f)∘F) z₀ v := by
  intro z s f g a h A n N J aux lower margin
  have fst : f z=s := by
    change H.rechart p q (F z₀)=_
    rw [Fz]
    exact H.rechart_val py q
  have Iso := H.rechart_iso py qy
  have Aux := H.actualS1_auxiliary_observer_metric_has_true_written_overlap_isometry V p q y py qy
  have fD : DifferentiableAt ℝ f z := by
    change DifferentiableAt ℝ (H.rechart p q) (F z₀)
    rw [Fz]
    exact Iso.smooth.differentiableAt (by simp)
  let D := fderiv ℝ f z
  have normEq (v w : SpaceTimeModel) : h (D v) (D w)=g v w := by
    have I := Iso.pair v w
    change chartB (coordTensor H.g q) (H.rechart p q (extChartAt STModel p y))
      (fderiv ℝ (H.rechart p q) (extChartAt STModel p y) v)
      (fderiv ℝ (H.rechart p q) (extChartAt STModel p y) w)=_ at I
    rw [H.rechart_val py q] at I
    simpa only [h,g,D,z,s,f,Fz] using I
  have auxEq (v w : SpaceTimeModel) : A (D v) (D w)=a v w := by
    have I := Aux.pair v w
    change chartB (H.actualS1AuxiliaryWrittenMetric V q) (H.rechart p q (extChartAt STModel p y))
      (fderiv ℝ (H.rechart p q) (extChartAt STModel p y) v)
      (fderiv ℝ (H.rechart p q) (extChartAt STModel p y) w)=_ at I
    rw [H.rechart_val py q] at I
    simpa only [A,a,D,z,s,f,Fz] using I
  have time : D n=N := by
    have H' := (H.actualS1_same_original_observer_widening_recharts_both_slots V p q y py qy 0 0 0).2
    simpa only [D,n,N,z,s,f,Fz] using H'
  have τ' : DifferentiableAt ℝ τ (f z) := fst.symm ▸ τD
  have fτ : DifferentiableAt ℝ (τ∘f) z := τ'.comp z fD
  have inner (u : SpaceTimeModel) (uA : a u u=1) (ug : g u u≤0) (un : g u n≤0) :
      (1/2:ℝ)≤fderiv ℝ (τ∘f) z u := by
    have m := margin (D u) ((auxEq u u).trans uA) ((normEq u u).trans_le ug) (by rwa [←time,normEq])
    rw [(τ'.hasFDerivAt.comp z fD.hasFDerivAt).fderiv]
    change (1/2:ℝ)≤fderiv ℝ τ (f z) (D u)
    rw [fst]
    exact m
  exact actualS1_the_same_signed_second_clock_pays_a_true_native_product_conormal_price F z₀ (τ∘f)
    FD fτ g a n c b c₀ b₀ aux inner lower

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_original_second_clock_has_its_true_physical_product_margin_across_any_original_ambient_rechart
