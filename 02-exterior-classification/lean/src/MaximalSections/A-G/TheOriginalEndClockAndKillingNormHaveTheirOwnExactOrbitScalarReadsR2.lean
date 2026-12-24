import C30RTod5TheTrueOriginalEndClockAutomaticallyMakesItsOwnAnnularSharpTensorTemporalR4
import C30RTod5TheTrueUnchangedStationarySharpTensorHasItsOriginalBlockCocycleR6

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

/-- The original normalized clock vector in a quotient chart is
chosen using the actual original q, not any new height graph. -/
def c30rTod5OriginalLiftAt (H : ClassificationInput (M:=M) (S:=U))
    (p q : C30RBase H) (s : ℝ) : SpaceTimeModel :=
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  actualAxisRepack.symm (s,extChartAt CutModel p q)

def c30rTod5OriginalTrueOrbitInverseClock (D : RestActualOriginalPhysicalEndReceipt H τ)
    (q : C30RBase H) : ℝ :=
  ((c30rSourceMetric D q (c30rTod5OriginalLiftAt H q q 0))⁻¹) 0 0

/-- All old timelike-clock and bounded-Killing-potential prices in
the filling compare the very same scalars on the actual orbit
space. For any original chart around q, and the same D-clock level
t, there is literally the same physical event, and its original
inverse clock entry is the orbit's canonical one. No lapse
of either eventual maximal section is used. -/
theorem c30rTod5_the_original_matched_end_clock_prices_are_real_orbit_scalars_in_all_original_rooms
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p q : C30RBase H) (t : ℝ) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    q∈(extChartAt CutModel p).source→
    let z := c30rTod5OriginalLiftAt H p q t
    c30rInsideSource H p z ∧
    c30rSourceRoom D p z=(D.product (t,q)).val ∧
    ((c30rSourceMetric D p z)⁻¹) 0 0=c30rTod5OriginalTrueOrbitInverseClock D q := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  intro Hq z
  let ep := extChartAt CutModel p
  let eq := extChartAt CutModel q
  have Z : c30rInsideSource H p z := by
    change (actualAxisRepack (actualAxisRepack.symm (t,ep q))).2∈ep.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ep.map_source Hq
  have atPoint : c30rSourceRoom D p z=(D.product (t,q)).val := by
    change (D.product ((actualAxisRepack (actualAxisRepack.symm (t,ep q))).1,
      ep.symm (actualAxisRepack (actualAxisRepack.symm (t,ep q))).2)).val=_
    rw [ContinuousLinearEquiv.apply_symm_apply,ep.left_inv Hq]
  let w := c30rTod5OriginalLiftAt H q q t
  let w₀ := c30rTod5OriginalLiftAt H q q 0
  have Rq : q∈eq.source := mem_extChartAt_source q
  have W₀ : c30rInsideSource H q w₀ := by
    change (actualAxisRepack (actualAxisRepack.symm (0,eq q))).2∈eq.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact eq.map_source Rq
  have W : c30rInsideSource H q w := by
    change (actualAxisRepack (actualAxisRepack.symm (t,eq q))).2∈eq.target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact eq.map_source Rq
  let φ (y : SpaceModel) := eq (ep.symm y)
  let J := actualSpatialJacobian φ (ep q)
  let P := actualFillingStationaryBlock J
  have nQ : ep.symm (actualAxisRepack z).2 ∈eq.source := by
    change ep.symm (actualAxisRepack (actualAxisRepack.symm (t,ep q))).2∈eq.source
    rw [ContinuousLinearEquiv.apply_symm_apply,ep.left_inv Hq]
    exact Rq
  have changeG := c30rTod5_the_same_original_stationary_sharp_metric_glues_on_each_actual_quotient_chart_overlap
    D Q p q 1 z Z nQ
  have E : c30rGSharpFromOriginal D Q p 1 z=P.transpose*c30rGSharpFromOriginal D Q q 1 w*P := by
    simpa only [z,ep,eq,w,c30rTod5OriginalLiftAt,c30rTod5StationaryLiftOfOriginalSpatialChange,
      ContinuousLinearEquiv.apply_symm_apply,ep.left_inv Hq,J,P,φ] using changeG
  have old (p : C30RBase H) (z : SpaceTimeModel) (inside : c30rInsideSource H p z) :
      c30rGSharpFromOriginal D Q p 1 z=c30rSourceMetric D p z := by
    ext i j
    rw [c30rEveryChartReadsSameSharpGlobalTensor D Q p 1 z inside i j,c30rSharpIdentityAtOriginalParameter]
    rfl
  have detF (p : C30RBase H) (z : SpaceTimeModel) (inside : c30rInsideSource H p z) :
      (c30rSourceMetric D p z).det≠0 := by
    have h := (c30rTod5_same_raw_original_chart_receives_its_true_sharp_Lorentz_data_before_any_local_graph
      D Q p 1 (by norm_num) z inside (Or.inl rfl)).1
    rw [old p z inside] at h
    exact h.ne
  rw [old p z Z,old q w W] at E
  have t_move : w₀+t • eAxis 0=w := by
    apply actualAxisRepack.injective
    rw [actual_axisRepack_translate]
    simp only [w₀,w,c30rTod5OriginalLiftAt,ContinuousLinearEquiv.apply_symm_apply,zero_add]
  have same := c30rSourceMetricFlow D q w₀ W₀ t
  rw [t_move] at same
  refine ⟨Z,atPoint,?_⟩
  change ((c30rSourceMetric D p z)⁻¹) 0 0=((c30rSourceMetric D q w₀)⁻¹) 0 0
  rw [(actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    J _ _ (detF p z Z) (detF q w W) E).1,same]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_matched_end_clock_prices_are_real_orbit_scalars_in_all_original_rooms
