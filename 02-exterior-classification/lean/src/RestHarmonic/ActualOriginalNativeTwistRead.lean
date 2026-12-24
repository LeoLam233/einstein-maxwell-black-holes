import integration_tod3.RestActualOriginalHarmonicKomarLens
import integration_tod3.RestActualTwistFarPhysicalRate
import TOD4_ORIGINAL_PRIMITIVE_CHART_READ_R2
import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7

/-! The original corrected twist on the native physical harmonic
section. Time rescaling occurs **twice**: once in the corrected
two-form and once in its contraction. This is not a new twist
primitive and its normalization constant is not changed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_written_twist_is_corrected_Komar_time_row
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (x : SpaceTimeModel) (hx : x∈V)
    (i : Ix4) :
    restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation x i=
      restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation x 0 i := by
  unfold restActualWrittenCorrectedTwist restActualWrittenCorrectedKomarIm
  simp only [Matrix.of_apply]
  rw [C.electricRead x hx i,C.magneticRead x hx i]
  rfl

theorem rest_mass_actual_native_chart_twist_diff_is_same_c_squared_primitive
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    {B : ActualSpatialMetricAtlas Y} (L : RestActualNativeSection B H.outside)
    (a b ψ : M→ℝ)
    (Dψ : ∀ p∈H.outside, HasMFDerivAt STModel RModel ψ p
      (actualCorrectedTwistTwo H o a b p (H.T p)))
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ c : ℝ)
    (p : Y) (y : SpaceModel) (hy : restTimeWrittenSlice τ y∈V)
    (S : RestMassActualHarmonicKomarLens C L o a b p y τ c) (i : Ix4) :
    chartPartial (fun w=>c^2*ψ ((extChartAt STModel S.q).symm (S.f w)))
      (restTimeWrittenSlice τ y) i=
        restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation
          (restTimeWrittenSlice τ y) i := by
  let x := restTimeWrittenSlice τ y
  let e := extChartAt STModel S.q
  let K := actualCorrectedTwistTwo H o a b
  let K₀ := coordTensor K S.q
  let f := S.f
  let fψ := fun w=>c^2*ψ (e.symm (f w))
  have out : e.symm (f x)∈H.outside := S.sectionMatch.eq_of_nhds ▸ L.image (mem_univ _)
  have ft : f x∈e.target := S.maps S.near
  have d := ((S.smooth x S.near).contDiffAt (S.openW.mem_nhds S.near)).differentiableAt (by simp)
  have D := actualOriginalPrimitive_chartDerivative H K ψ S.q (f x) ft (Dψ _ out)
  let T := writtenGenerator H.flow S.q
  have C₀ : physicalOneCoord K H.T S.q (f x)=chartB K₀ (f x) (T (f x)) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [←sum_smul_eAxis w,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul]
    apply congrArg (fun r : ℝ=>w j • r)
    have E := actualOriginalPrimitive_chart_contraction H K ψ S.q (f x) ft (Dψ _ out) j
    rw [chartPartial,D.fderiv] at E
    exact E.trans ((chartB_argRightAxis K₀ (f x) (T (f x)) j).symm)
  have fD : HasFDerivAt fψ
      (c^2 • ((chartB K₀ (f x) (T (f x))).comp (fderiv ℝ f x))) x := by
    rw [←C₀]
    exact (D.comp x d.hasFDerivAt).const_mul (c^2)
  have writeK := rest_mass_actual_normalized_written_Komar_reads_one_ambient_form H o a b S.q f S.window
    S.openW S.smooth S.maps c S.time x S.near out C.orientation C.sign S.sign
  have eq := rest_mass_actual_written_corrected_Komar_local
    (g:=C.metric) (g':=actualCoordinatePull f (coordTensor H.g S.q))
    (F:=C.faraday) (F':=actualCoordinatePull f (coordTensor H.F S.q))
    (a:=C.electric) (a':=fun w=>c*a (e.symm (f w)))
    (b:=C.magnetic) (b':=fun w=>c*b (e.symm (f w)))
    x C.orientation S.metricMatch S.fieldMatch S.electricMatch S.magneticMatch
  have R : restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation x=
      c • actualCoordinatePull f K₀ x := eq.trans writeK
  change chartPartial fψ x i=_
  rw [rest_mass_actual_written_twist_is_corrected_Komar_time_row C x hy i,R,
    chartPartial,fD.fderiv,_root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
    Matrix.smul_apply,smul_eq_mul,actual_coordinatePull_chartB f K₀ x d 0 i,S.time x S.near,map_smul,_root_.smul_apply,smul_eq_mul]
  change c^2*(chartB K₀ (f x) (T (f x)) (fderiv ℝ f x (eAxis i)))=
    c*(c*(chartB K₀ (f x) (T (f x)) (fderiv ℝ f x (eAxis i))))
  ring

#print axioms rest_mass_actual_written_twist_is_corrected_Komar_time_row
#print axioms rest_mass_actual_native_chart_twist_diff_is_same_c_squared_primitive
end
end EMClassification.Tod3.RestHarmonic
