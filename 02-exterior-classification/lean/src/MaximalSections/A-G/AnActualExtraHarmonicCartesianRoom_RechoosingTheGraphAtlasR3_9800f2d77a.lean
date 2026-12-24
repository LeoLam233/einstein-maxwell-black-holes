import C30RTod5TheSameActuallySolvedOldGraphHasOneNonpositiveUnweightedCartesianTestOnItsTwoTrueEqualOuterAnnuliR4
import integration_tod3.SpinActualSpatialVolumeOverlap

namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][MeasurableSpace X][BorelSpace X]
  [Nonempty X][SecondCountableTopology X]

/-- The true additional Cartesian harmonic frame does not replace
any selected chart or height of the solved maximal graph. Its
reference density is the very same measure read by the actual
old atlas on the whole extra room. -/
theorem c30rTod5_the_actual_old_reference_volume_has_its_genuine_write_in_an_additional_physical_harmonic_annular_chart
    (A:ActualSpatialMetricAtlas X)(e:OpenPartialHomeomorph X SpaceModel)(z:X)
    (g:SpaceModel→Matrix Ix3 Ix3 ℝ)
    (d:∀p x,x∈e.source∩(A.chart p).source→DifferentiableAt ℝ (A.chart p∘e.symm) (e x))
    (metric:∀p x,x∈e.source∩(A.chart p).source→
      g (e x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p∘e.symm) (e x)):
    A.volume.restrict e.source=
      nullAreaWrittenChartMeasure e z volume (actualHorizontalChartDensity g):=by
  let U (p:X):Set X:=(A.chart p).source
  have op(p:X):IsOpen (U p):=(A.chart p).open_source
  have covers:univ⊆⋃p,U p:=fun x _=>mem_iUnion.mpr ⟨x,A.memSource x⟩
  obtain ⟨k,kc⟩:=isLindelof_univ.indexed_countable_subcover U op covers
  let μ:=nullAreaWrittenChartMeasure e z volume (actualHorizontalChartDensity g)
  have sameRoom(p:X):μ.restrict (e.source∩U p)=(A.chartVolume p).restrict (e.source∩U p):=by
    let f:=A.chart p
    let F:=f∘e.symm
    apply nullArea_written_overlap_measure e f z p volume
      (actualHorizontalChartDensity g) (actualHorizontalChartDensity (A.metric p)) F (fderiv ℝ F)
    · intro x hx
      exact congrArg f (e.left_inv hx.1)
    · intro x hx
      exact (d p x hx).hasFDerivAt
    · intro x hx
      have E:F (e x)=f x:=congrArg f (e.left_inv hx.1)
      have nonneg:0≤(A.metric p (F (e x))).det:=by
        rw [E]
        exact (A.metricPositive p (f x) (f.map_source hx.2)).le
      change Real.sqrt (g (e x)).det= |(fderiv ℝ F (e x)).det| * actualHorizontalChartDensity (A.metric p) (f x)
      rw [metric p x hx,←E]
      exact actual_native_spatial_same_volume_density (A.metric p) F (e x) nonneg
  have eq(p:X){V:Set X}(Vm:MeasurableSet V)(VV:V⊆e.source∩U p):
      A.volume V=μ V:=by
    have A₀:=congrArg (fun η:Measure X=>η V) (A.volume_read p)
    have T:=congrArg (fun η:Measure X=>η V) (sameRoom p)
    rw [Measure.restrict_apply Vm,Measure.restrict_apply Vm,inter_eq_self_of_subset_left (VV.trans inter_subset_right)] at A₀
    rw [Measure.restrict_apply Vm,Measure.restrict_apply Vm,inter_eq_self_of_subset_left VV] at T
    exact A₀.trans T.symm
  ext V Vm
  rw [Measure.restrict_apply Vm]
  change A.volume (V∩e.source)=μ V
  have Ms:MeasurableSet (V∩e.source):=Vm.inter e.open_source.measurableSet
  have Msc:V∩e.source⊆⋃ n,U (k n):=fun x _=>kc (mem_univ x)
  obtain ⟨P,Pm,PU,D,union⟩:=rayFlux_disjoint_borel_pieces (V∩e.source) (U∘k) Ms
    (fun n=>(op (k n)).measurableSet) Msc
  have eqn (n:ℕ):A.volume (P n)=μ (P n):=by
    apply eq (k n) (Pm n)
    intro x hx
    have xV:x∈V∩e.source:=union ▸ mem_iUnion.mpr ⟨n,hx⟩
    exact ⟨xV.2,PU n hx⟩
  have msame:μ (V∩e.source)=μ V:=by
    unfold μ
    rw [nullAreaWrittenChartMeasure_apply _ _ _ _ Ms,nullAreaWrittenChartMeasure_apply _ _ _ _ Vm]
    simp only [inter_assoc,inter_self]
  calc
    _=A.volume (⋃n,P n):=by rw [union]
    _=∑' n,A.volume (P n):=measure_iUnion D Pm
    _=∑' n,μ (P n):=tsum_congr eqn
    _=μ (⋃n,P n):=(measure_iUnion D Pm).symm
    _=_:=by rw [union,msame]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_reference_volume_has_its_genuine_write_in_an_additional_physical_harmonic_annular_chart
