import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_MIXED_PARAMETER_FLUX_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FIXED_VOLUME_SYMBOL_EXACT

/-! On the same actual stationary background chart, the varied
height supplies a slope ray. Its exact numerator is affine and
its exact pressure quadratic, with the original symmetric inverse. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFillingSameWrittenSlopeRay (p v : GraphSlopeField) (t : ℝ) : GraphSlopeField :=
  fun y j=>p y j+t*v y j

def actualFillingNativePressureFirst
    (G : Cov2) (p v : GraphSlopeField) (z : SpaceTimeModel) : ℝ :=
  -2*(∑ i : Ix3,((∑ j : Ix3,(G z)⁻¹ i.succ j.succ*p z j)-(G z)⁻¹ i.succ 0)*v z i)

def actualFillingNativePressureSecond (G : Cov2) (v : GraphSlopeField) (z : SpaceTimeModel) : ℝ :=
  -(∑ i : Ix3,∑ j : Ix3,(G z)⁻¹ i.succ j.succ*v z i*v z j)

def actualFillingNativeNumeratorFirst (G : Cov2) (v : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (i : Ix3) (y : SpaceModel) : ℝ :=
  Real.sqrt (-(G (r y)).det)*(∑ j : Ix3,(G (r y))⁻¹ i.succ j.succ*v (r y) j)

theorem actualFilling_height_ray_has_exact_written_affine_numerator
    (G : Cov2) (p v : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (i : Ix3) (y : SpaceModel) (t : ℝ) :
    actualFillingNativeGraphNumerator G (actualFillingSameWrittenSlopeRay p v t) r i y=
      actualFillingRayAffine (actualFillingNativeGraphNumerator G p r i)
        (actualFillingNativeNumeratorFirst G v r i) t y := by
  unfold actualFillingNativeGraphNumerator actualFillingNativeNumeratorFirst actualFillingRayAffine
    actualFillingSameWrittenSlopeRay
  have Q :
      (∑ j : Ix3,(G (r y))⁻¹ i.succ j.succ*(p (r y) j+t*v (r y) j))=
        (∑ j : Ix3,(G (r y))⁻¹ i.succ j.succ*p (r y) j)+
        t*(∑ j : Ix3,(G (r y))⁻¹ i.succ j.succ*v (r y) j) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _=>by ring)
  rw [Q]
  ring

theorem actualFilling_height_ray_has_exact_written_quadratic_pressure
    (G : Cov2) (p v : GraphSlopeField) (r : SpaceModel→SpaceTimeModel)
    (y : SpaceModel) (t : ℝ) (sym : ((G (r y))⁻¹).transpose=(G (r y))⁻¹) :
    stationaryGraphPressure G (actualFillingSameWrittenSlopeRay p v t) (r y)=
      actualFillingRayQuadratic (fun x=>stationaryGraphPressure G p (r x))
        (actualFillingNativePressureFirst G p v∘r) (actualFillingNativePressureSecond G v∘r) t y := by
  let x := r y
  let a : SpaceModel := WithLp.toLp 2 (p x)
  let b : SpaceModel := WithLp.toLp 2 (v x)
  have H := actualFilling_stationary_graph_pressure_ray G x a b sym t
  change stationaryGraphPressure G (actualFillingGraphDirectionalSlope a b t) x=_
  have P : stationaryGraphPressure G (fun _ i=>a i) x=stationaryGraphPressure G p x := rfl
  rw [H,P]
  unfold actualFillingNativePressureFirst actualFillingNativePressureSecond actualFillingRayQuadratic
  dsimp only [Function.comp_apply,x,a,b]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_height_ray_has_exact_written_affine_numerator
#print axioms EMClassification.Tod4.actualFilling_height_ray_has_exact_written_quadratic_pressure