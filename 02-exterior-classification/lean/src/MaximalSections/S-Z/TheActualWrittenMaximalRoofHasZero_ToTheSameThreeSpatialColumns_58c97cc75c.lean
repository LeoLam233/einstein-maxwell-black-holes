import C30RTod5TheActualOldAdaptedHorizontalRoofReadsItsOwnNormalDivergenceAsTheTrueGeometricMaximalGaugeR2
import C30RTod5TheSameActualOldMaximalSectionRetainsItsMeasuredNormalAndGaugeInARegularTimeMixingSpacetimeRegraphR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

/-- The written shape trace depends linearly on the actual value of the
normal. Its derivatives do not enter. -/
theorem c30rTod5_the_actual_native_shape_trace_reads_only_the_same_pointwise_normal_coefficient
    (G:Cov2)(j n m:V→E)(x:V)(c:ℝ)(same:m x=c • n x):
    actualGraphImmersionMaximalGauge G j m x=c*actualGraphImmersionMaximalGauge G j n x:=by
  unfold actualGraphImmersionMaximalGauge
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>?_))
  change ((actualGraphImmersionNativeH G j x)⁻¹) i k*
      (-chartB G (j x) (m x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis k)))=
    c*(((actualGraphImmersionNativeH G j x)⁻¹) i k*
      (-chartB G (j x) (n x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis k))))
  rw [same]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- At the same actual horizontal roof every vector annihilating its three
spatial columns lies on the same normal line, with no orientation or
off-surface extension premise. -/
theorem c30rTod5_the_same_old_horizontal_normal_line_is_found_from_its_three_actual_written_tangents
    (G:Cov2)(y:V)(a b:E):
    let z:=restTimeWrittenSlice 0 y
    IsUnit (G z).det→(∀u v,chartB G z u v=chartB G z v u)→
    chartB G z a (eAxis 0)≠0→
    (∀w:V,chartB G z a (fderiv ℝ (restTimeWrittenSlice 0) y w)=0)→
    (∀w:V,chartB G z b (fderiv ℝ (restTimeWrittenSlice 0) y w)=0)→
    b=(chartB G z b (eAxis 0)/chartB G z a (eAxis 0)) • a:=by
  intro z D S P orth orth'
  let c:=chartB G z b (eAxis 0)/chartB G z a (eAxis 0)
  have trueAxis(i:Ix3):fderiv ℝ (restTimeWrittenSlice 0) y (endUnitAxis i)=eAxis i.succ:=by
    rw [(rest_time_written_slice_hasFDerivAt 0 y).fderiv,rest_spatial_to_true_axes]
  have ax(i:Ix4):chartB G z b (eAxis i)=chartB G z (c • a) (eAxis i):=by
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      exact (div_mul_cancel₀ _ P).symm
    · have X:=orth (endUnitAxis j)
      have Y:=orth' (endUnitAxis j)
      rw [trueAxis] at X Y
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,X,Y,mul_zero]
  apply rest_mass_actual_written_metric_right_slot_nondegenerate G z b (c • a) D
  intro v
  rw [S v b,S v (c • a)]
  conv_lhs => rw [←sum_smul_eAxis v]
  conv_rhs => rw [←sum_smul_eAxis v]
  simp only [map_sum,map_smul,smul_eq_mul,ax]

/-- The same roof after a regular actual spatial recut remains maximal for
its genuine pushed normal, regardless of the sign of the latter. -/
theorem c30rTod5_the_same_original_roof_keeps_zero_maximal_trace_for_its_own_normal_line_in_each_actual_spatial_recut
    (G:Cov2)(R:V→V)(n m:V→E)(x:V):
    let j:=restTimeWrittenSlice (0:ℝ)
    let y:=R x
    let z:=j y
    MetricConnectionAt G z→IsUnit (G z).det→
    ContDiffAt ℝ 2 R x→(actualSpatialJacobian R x).det≠0→
    (actualGraphImmersionNativeH G j y).det≠0→
    (∀w,chartB G z (n y) (fderiv ℝ j y w)=0)→
    chartB G z (n y) (eAxis 0)≠0→
    (∀w,chartB G z (m x) (fderiv ℝ j y w)=0)→
    actualGraphImmersionMaximalGauge G j n y=0→
    actualGraphImmersionMaximalGauge G (j∘R) m x=0:=by
  intro j y z cn g rc rd hd ort time mOrt zero
  have jS:ContDiff ℝ ∞ j:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have orthLine:=c30rTod5_the_same_old_horizontal_normal_line_is_found_from_its_three_actual_written_tangents
    G y (n y) (m x) g cn.symm time ort mOrt
  have near:∀ᶠ q in 𝓝 x,DifferentiableAt ℝ R q ∧ DifferentiableAt ℝ j (R q):=
    ((rc.of_le (by norm_num):ContDiffAt ℝ 1 R x).eventually (by norm_num)).mono
      (fun q h=>⟨h.differentiableAt (by norm_num),jS.differentiable (by simp) _⟩)
  have re:=actualGraph_same_true_maximal_condition_under_spatial_rechart G j n R x cn
    (jS.contDiffAt.of_le (by simp)) rc near ort hd rd
  rw [c30rTod5_the_actual_native_shape_trace_reads_only_the_same_pointwise_normal_coefficient
    G (j∘R) (n∘R) m x _ orthLine,re,zero,mul_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_roof_keeps_zero_maximal_trace_for_its_own_normal_line_in_each_actual_spatial_recut
