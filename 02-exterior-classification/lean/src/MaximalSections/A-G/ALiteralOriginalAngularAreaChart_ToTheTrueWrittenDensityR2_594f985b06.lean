import C30RTod5TheSameMeasuredAngularMetricPaysItsActualWrittenDensityAndFullOpenSupportOnItsOwnCarrierR4
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Any integrand supported in one actual chart has this exact physical
integral. The measurable extensions are only used inside the equality
of pushed measures and make no global smoothness assumption keep a chart
outside its actual domains. -/
theorem c30rTod5_the_exact_original_area_of_one_true_chart_transports_every_supported_physical_integral
    {Y:Type*} [TopologicalSpace Y][MeasurableSpace Y][BorelSpace Y]
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)
    (read:∀i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source)
    (i:Y)(positive:∀ z∈(B.chart i).target,0<B.realDensity i z)
    (F:Y→ℝ)(FM:Measurable F)(off:∀x,x∉(B.chart i).source→F x=0) :
    ∫ x,F x ∂μ=∫ z in (B.chart i).target,B.realDensity i z*F ((B.chart i).symm z) := by
  classical
  let e:=B.chart i
  let b:=nullAreaChartExtension e i
  let q:=nullAreaChartExtension e.symm (e i)
  let ρ:=B.realDensity i
  let ν:Measure LabelPlane:=volume.restrict e.target
  let d:=fun z=>ENNReal.ofReal (ρ z)
  have bm:Measurable b:=nullAreaChartExtension_measurable e i
  have qm:Measurable q:=nullAreaChartExtension_measurable e.symm (e i)
  have bR(z:LabelPlane)(Z:z∈e.target):b z=e.symm z:=by
    unfold b nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ Z
  have qR(x:Y)(X:x∈e.source):q x=e x:=by
    unfold q nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ X
  have law:Measure.map q (μ.restrict e.source)=ν.withDensity d:=by
    rw [←restrict_withDensity e.open_target.measurableSet]
    exact c30rTod5_the_original_angular_metric_measure_has_its_literal_local_written_density B μ read i
  have keep : e.source.indicator F=F:=by
    funext x
    by_cases h:x∈e.source
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h,off x h]
  have dm:AEMeasurable d ν:=
    (ENNReal.continuous_ofReal.comp_continuousOn (B.densityContinuous i)).aemeasurable e.open_target.measurableSet
  calc
    _=∫x,F x ∂μ.restrict e.source:=by rw [←integral_indicator e.open_source.measurableSet,keep]
    _=∫z,(F∘b) z ∂ν.withDensity d:=by
      rw [←law,integral_map qm.aemeasurable (FM.comp bm).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x X
      rw [Function.comp_apply,qR x X,bR _ (e.map_source X),e.left_inv X]
    _=_:=by
      rw [integral_withDensity_eq_integral_toReal_smul₀ dm
        (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z Z
      rw [Function.comp_apply,bR z Z,ENNReal.toReal_ofReal (positive z Z).le]
      rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_exact_original_area_of_one_true_chart_transports_every_supported_physical_integral