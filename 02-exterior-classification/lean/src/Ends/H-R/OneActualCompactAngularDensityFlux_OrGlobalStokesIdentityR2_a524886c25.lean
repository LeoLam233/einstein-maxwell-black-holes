import C30RTod5TheSameMeasuredAngularMetricPaysItsActualWrittenDensityAndFullOpenSupportOnItsOwnCarrierR4
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace EMClassification.C30RSeatEnds
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open EMClassification EMClassification.Tod4
noncomputable section

private theorem integralOfWrittenPartial (f:LabelPlane→ℝ)(s:ContDiff ℝ 1 f)
 (k:HasCompactSupport f)(v:LabelPlane):
 Integrable (fun x=>fderiv ℝ f x v) ∧ (∫x,fderiv ℝ f x v)=0:=by
 let d:=fun x=>fderiv ℝ f x v
 have id':Integrable d:=((s.fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport (k.fderiv_apply ℝ v)
 have ip:Integrable f:=s.continuous.integrable_of_hasCompactSupport k
 have j:=integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
   (μ:=(volume:Measure LabelPlane)) (B:=ContinuousLinearMap.mul ℝ ℝ)
   (f:=fun _:LabelPlane=>(1:ℝ)) (f':=fun _=>0) (g:=f) (g':=d) (v:=v)
   (by simp) (by simpa using id') (by simpa using ip)
   (fun x _=>(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).hasLineDerivAt v)
   (fun x _=>(s.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
 exact ⟨id',by simpa using j⟩

/-- The physical integral is with the unchanged area measure. A real
compactly localized vector density is only differentiated in its actual
chart; its weighted ordinary divergence, not an assumed integral, is
what is read back as h on the carrier. -/
theorem the_compact_current_on_an_actual_angular_room_has_zero_integral_in_the_original_volume_from_its_literal_derivatives_and_the_real_metric_density
 {C:Type*}[TopologicalSpace C][MeasurableSpace C][BorelSpace C]
 (A:ActualOriginalAngleMetricAtlas C)(μ:Measure C)
 (read:∀i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
 (i:C)(h:C→ℝ)(hm:Measurable h)(axis:Fin 2→LabelPlane)(J:Fin 2→LabelPlane→ℝ)
 (reg:∀l,ContDiff ℝ 1 (J l))(supp:∀l,HasCompactSupport (J l))
 (inside:∀l,tsupport (J l)⊆(A.chart i).target)(off:∀x,x∉(A.chart i).source→h x=0)
 (flux:∀z,z∈(A.chart i).target→
  A.realDensity i z*h ((A.chart i).symm z)=∑l:Fin 2,fderiv ℝ (J l) z (axis l)):
 (∫x,h x ∂μ)=0:=by
 classical
 let e:=A.chart i
 let d:=A.realDensity i
 let w:=fun z=>ENNReal.ofReal (d z)
 let f:=nullAreaChartExtension e.symm (e i)
 let b:=nullAreaChartExtension e i
 have fm:Measurable f:=nullAreaChartExtension_measurable e.symm (e i)
 have bm:Measurable b:=nullAreaChartExtension_measurable e i
 have fx(x:C)(hx:x∈e.source):f x=e x:=by
   change nullAreaChartExtension e.symm (e i) x=e x
   unfold nullAreaChartExtension;exact piecewise_eq_of_mem e.source _ _ hx
 have bz(z:LabelPlane)(hz:z∈e.target):b z=e.symm z:=by
   change nullAreaChartExtension e i z=e.symm z
   unfold nullAreaChartExtension;exact piecewise_eq_of_mem e.target _ _ hz
 let ν:Measure LabelPlane:=volume.restrict e.target
 have fr:Measure.map f (μ.restrict e.source)=ν.withDensity w:=by
   rw [show Measure.map f (μ.restrict e.source)=((volume:Measure LabelPlane).withDensity w).restrict e.target from
     c30rTod5_the_original_angular_metric_measure_has_its_literal_local_written_density A μ read i]
   exact restrict_withDensity e.open_target.measurableSet w
 have wm:AEMeasurable w ν:=(ENNReal.continuous_ofReal.comp_continuousOn (A.densityContinuous i)).aemeasurable e.open_target.measurableSet
 let D:=fun z=>∑l:Fin 2,fderiv ℝ (J l) z (axis l)
 have zd(z:LabelPlane)(hz:z∉e.target):D z=0:=by
   apply Finset.sum_eq_zero
   intro l _
   exact image_eq_zero_of_notMem_tsupport (f:=fun x=>fderiv ℝ (J l) x (axis l)) (x:=z) (fun h=>hz (inside l ((tsupport_fderiv_apply_subset ℝ (axis l)) h)))
 calc
  (∫x,h x ∂μ)=∫x in e.source,h x ∂μ:= (setIntegral_eq_integral_of_forall_compl_eq_zero off).symm
  _=∫z,h (b z) ∂(Measure.map f (μ.restrict e.source)):=by
    rw [integral_map (f:=fun z=>h (b z)) (μ:=μ.restrict e.source) fm.aemeasurable (hm.comp bm).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) e.open_source.measurableSet] with x hx
    rw [fx x hx,bz _ (e.map_source hx),e.left_inv hx]
  _=∫z in e.target,D z:=by
    rw [fr,integral_withDensity_eq_integral_toReal_smul₀ wm (Eventually.of_forall (fun z=>(ENNReal.ofReal_lt_top:ENNReal.ofReal (d z)<(⊤:ℝ≥0∞))))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) e.open_target.measurableSet] with z hz
    have dp:0≤d z:=Real.sqrt_nonneg _
    simp only [w,ENNReal.toReal_ofReal dp,smul_eq_mul,bz z hz]
    exact flux z hz
  _=∫z,D z:=setIntegral_eq_integral_of_forall_compl_eq_zero zd
  _=0:=by
    have v(l:Fin 2):=integralOfWrittenPartial (J l) (reg l) (supp l) (axis l)
    change (∫z,∑l:Fin 2,fderiv ℝ (J l) z (axis l))=0
    rw [integral_finsetSum _ (fun l _=>(v l).1)]
    exact Finset.sum_eq_zero (fun l _=>(v l).2)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_compact_current_on_an_actual_angular_room_has_zero_integral_in_the_original_volume_from_its_literal_derivatives_and_the_real_metric_density
