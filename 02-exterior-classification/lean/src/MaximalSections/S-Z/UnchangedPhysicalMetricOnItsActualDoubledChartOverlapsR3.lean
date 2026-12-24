import C30RTod5TheLiteralFillingCentersItsOriginalCoreChartsR2
import C30RTod5NativeFillingChartCocycleR2
import C30RTod5TheTrueUnchangedStationarySharpTensorHasItsOriginalBlockCocycleR6

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- Restricting the ACTUAL original quotient charts to the unmodified
part of either copy of the compact filling also restricts the original
stationary tensor with its exact physical four columns.  The native
transition derivative in the filled manifold is the old one on a
whole open germ, not just a map having the same value at the center.
This is the true old-to-old part of the metric compatibility of the
finite double. -/
theorem c30rTod5_both_literal_filling_copies_inherit_the_same_original_sharp_metric_and_its_native_stationary_cocycle
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    {K : Set (C30RBase H)} {d : K→ℝ} {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (native : letI := H.actualOrbitChartedSpace
      ∀ p x,x∈(A.core p).source→
        x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val) :
    let C := A.closedWrittenDoubleCover.repackNative L
    ∀ (p q : C30RBase H) (b c : Bool) (x : ActualFillingDouble d),
      let i : ActualFillingWrittenDoubleIndex (C30RBase H) J := .inl (b,p)
      let j : ActualFillingWrittenDoubleIndex (C30RBase H) J := .inl (c,q)
      x∈(C.chart i).source→x∈(C.chart j).source→
      let y := C.chart i x
      let z := C.chart j x
      let P := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i j) y)
      ∀ s t : ℝ,
        c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (t,y))=
          P.transpose*c30rGSharpFromOriginal D Q q s (actualAxisRepack.symm (t,z))*P := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  intro C
  have read (p : C30RBase H) (b : Bool) (x : ActualFillingDouble d)
      (B : x∈(C.chart (.inl (b,p))).source) :
      x.val.2.val∈(extChartAt CutModel p).source ∧
        C.chart (.inl (b,p)) x=(extChartAt CutModel p) x.val.2.val := by
    have B' : x∈(A.writtenDoubleChart (.inl (b,p))).source := by
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (b,p))).source at B
      rwa [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (b,p))] at B
    have X : x.val.2∈(A.core p).source := B'.1
    exact native p _ X
  intro p q b c x i j Xi Xj y z P s t
  let e := extChartAt CutModel p
  let f := extChartAt CutModel q
  let Φ := fun u : SpaceModel=>f (e.symm u)
  have yp : y∈e.target := by
    change C.chart (.inl (b,p)) x∈e.target
    rw [(read p b x Xi).2]
    exact e.map_source (read p b x Xi).1
  have onQ : e.symm y∈f.source := by
    change e.symm (C.chart (.inl (b,p)) x)∈f.source
    rw [(read p b x Xi).2,e.left_inv (read p b x Xi).1]
    exact (read q c x Xj).1
  obtain ⟨X,Y⟩ := C.true_transition_reads_the_same_point i j x Xi Xj
  have ov : C.trueTransition i j=ᶠ[𝓝 y] Φ := by
    filter_upwards [(C.true_transition_domain_open i j).mem_nhds X] with v V
    have R : v∈(C.chart i).target ∧ (C.chart i).symm v∈(C.chart j).source := V
    let a := (C.chart i).symm v
    have ai : a∈(C.chart i).source := (C.chart i).map_target R.1
    have aj : a∈(C.chart j).source := R.2
    have va : v=e a.val.2.val := ((C.chart i).right_inv R.1).symm.trans (read p b a ai).2
    change C.chart (.inl (c,q)) a=f (e.symm v)
    rw [va,e.left_inv (read p b a ai).1]
    exact (read q c a aj).2
  have jac : P=actualFillingStationaryBlock (actualSpatialJacobian Φ y) := by
    change actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i j) y)=_
    unfold actualSpatialJacobian
    rw [ov.fderiv_eq]
  have fit : c30rInsideSource H p (actualAxisRepack.symm (t,y)) := by
    change (actualAxisRepack (actualAxisRepack.symm (t,y))).2∈e.target
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have main := c30rTod5_the_same_original_stationary_sharp_metric_glues_on_each_actual_quotient_chart_overlap
    D Q p q s (actualAxisRepack.symm (t,y)) fit
  dsimp only [ContinuousLinearEquiv.apply_symm_apply] at main
  specialize main onQ
  have fitZ : Φ y=z := ov.eq_of_nhds.symm.trans Y
  change c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (t,y))=_
  rw [jac]
  simpa only [c30rTod5StationaryLiftOfOriginalSpatialChange,ContinuousLinearEquiv.apply_symm_apply,
    show (extChartAt CutModel q) ( (extChartAt CutModel p).symm y)=z from fitZ] using main

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_both_literal_filling_copies_inherit_the_same_original_sharp_metric_and_its_native_stationary_cocycle
