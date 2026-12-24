import integration_tod3.RestActualJointBilinearPhysicalSource
import integration_tod3.RestActualSpatialJetBasis
import integration_tod3.StationaryActualCoordinateEM

/-! The fixed-frame reduced elliptic system is read from one
actual harmonic stationary chart of the physical field. The
principal part and all quadratic source slots use that same
chart, metric, Faraday tensor and pair of real potentials. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4 StationaryRicci ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

structure RestActualStationaryChart (V : Set SpaceTimeModel) where
  isOpen : IsOpen V
  metric : Cov2
  faraday : Cov2
  electric : SpaceTimeModel→ℝ
  magnetic : SpaceTimeModel→ℝ
  orientation : ℝ
  sign : orientation=1 ∨ orientation= -1
  metricSmooth : ∀ a b,ContDiffOn ℝ ∞ (fun z=>metric z a b) V
  fieldSmooth : ∀ a b,ContDiffOn ℝ ∞ (fun z=>faraday z a b) V
  electricSmooth : ContDiffOn ℝ ∞ electric V
  magneticSmooth : ContDiffOn ℝ ∞ magnetic V
  symmetric : ∀ z,(metric z).transpose=metric z
  negativeDet : ∀ z∈V,(metric z).det<0
  timelike : ∀ z∈V,metric z 0 0<0
  LorentzFrame : ∀ z∈V,∃ J : FourMatrix,
    IsUnit J.det ∧ metric z=J.transpose*ηLorentzFour*J
  stationaryMetric : ∀ z∈V,∀ i j,restWrittenMetricFirst metric z 0 i j=0
  skew : ∀ z∈V,∀ i j,faraday z i j= -faraday z j i
  electricRead : ∀ z∈V,∀ a,chartPartial electric z a=faraday z 0 a
  magneticRead : ∀ z∈V,∀ a,chartPartial magnetic z a=restWrittenSignedDual orientation metric faraday z 0 a
  harmonicDensity : ∀ z∈V,∀ j,(∑ i : Ix4,chartPartial
    (fun y=>originalHarmonicDensityInverse metric y i j) z i)=0
  physical : ∀ z∈V,EinsteinMaxwellAt metric faraday z

def RestActualStationaryChart.potential {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (m : Bool) : SpaceTimeModel→ℝ := if m then C.magnetic else C.electric

def RestActualStationaryChart.twoForm {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (m : Bool) : Cov2 := if m then restWrittenSignedDual C.orientation C.metric C.faraday else C.faraday

def RestActualStationaryChart.state {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (k : RestPhysicalComponent) (x : SpaceModel) : ℝ :=
  Sum.elim (fun ij=>C.metric (restTimeWrittenSlice τ x) ij.1 ij.2-originalRestFlatMetric ij.1 ij.2)
    (fun m=>C.potential m (restTimeWrittenSlice τ x)) k

def RestActualStationaryChart.principal {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (x : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  restSpatialBlock ((C.metric (restTimeWrittenSlice τ x))⁻¹)

theorem rest_actual_stationary_potential_smooth {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (m : Bool) : ContDiffOn ℝ ∞ (C.potential m) V := by
  cases m
  · exact C.electricSmooth
  · exact C.magneticSmooth

theorem rest_actual_stationary_potential_reads_form {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (m : Bool) (z : SpaceTimeModel) (hz : z∈V) (a : Ix4) :
    chartPartial (C.potential m) z a=C.twoForm m z 0 a := by
  cases m
  · exact C.electricRead z hz a
  · exact C.magneticRead z hz a

theorem rest_actual_stationary_twoForm_skew {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (m : Bool) (z : SpaceTimeModel) (hz : z∈V) (a b : Ix4) :
    C.twoForm m z a b= -C.twoForm m z b a := by
  cases m
  · exact C.skew z hz a b
  · change C.orientation*hodgeTwo C.metric C.faraday z a b=
      -(C.orientation*hodgeTwo C.metric C.faraday z b a)
    rw [show hodgeTwo C.metric C.faraday z a b= -hodgeTwo C.metric C.faraday z b a from
      congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M b a) (actual_hodge_chartMatrix_skew C.metric C.faraday z),mul_neg]

theorem rest_actual_stationary_twoForm_lower_trace {V : Set SpaceTimeModel}
    (C : RestActualStationaryChart V) (m : Bool) (z : SpaceTimeModel) (hz : z∈V) :
    ∀ d,restLowerMaxwellTrace (C.metric z)⁻¹ (chartLowerTwoNabla C.metric (C.twoForm m) z) d=0 := by
  let g := C.metric
  let B := C.twoForm m
  have Ne : ∀ᶠ w in 𝓝 z,w∈V := C.isOpen.mem_nhds hz
  have hG : MetricJetAt g z := fun a b=>
    ((C.metricSmooth a b z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hF : MetricJetAt C.faraday z := fun a b=>
    ((C.fieldSmooth a b z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hQ : MetricJetAt (fun y=>(g y)⁻¹) z := fun a b=>
    ((actualMatrix_inverse_coefficient_contDiffOn V g C.metricSmooth (fun y hy=>(C.negativeDet y hy).ne)
      a b z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hconn := actual_genericChartMetricConnectionAt g V C.isOpen C.metricSmooth
    (fun y a b=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M b a) (C.symmetric y))
    (fun y hy=>(C.negativeDet y hy).ne) z hz
  have hB : MetricJetAt B z := by
    cases m
    · exact hF
    · intro a b
      change DifferentiableAt ℝ (fun y=>C.orientation*hodgeTwo g C.faraday y a b) z
      exact (actual_hodge_chartSlot_differentiable g C.faraday V C.isOpen C.metricSmooth
        C.fieldSmooth C.negativeDet z hz a b).const_mul _
  have hMax : ∀ a b c,exteriorDerivative (hodgeTwo g B) z a b c=0 := by
    cases m
    · exact (C.physical z hz).2.2
    · exact rest_actual_signed_magnetic_Maxwell_from_original_dF g C.faraday B z C.orientation
        (Ne.mono C.LorentzFrame) hF (Ne.mono C.skew) (Filter.EventuallyEq.rfl)
        (C.physical z hz).2.1
  exact rest_actual_covariant_Maxwell_lower_trace_zero g B z hconn hG hB hQ
    (Ne.mono (fun y hy=>isUnit_iff_ne_zero.mpr (C.negativeDet y hy).ne))
    (C.symmetric z) (Ne.mono C.negativeDet)
    (Ne.mono (fun y hy=>rest_actual_stationary_twoForm_skew C m y hy)) hMax

theorem rest_actual_stationary_spatial_jet_same_state
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) (j : RestSpatialJetIndex) :
    restSpatialJointActualRead C.metric C.electric C.magnetic (restTimeWrittenSlice τ x) j=
      graphDir (endUnitAxis j.1) (C.state τ j.2) x := by
  rcases j with ⟨a,b⟩
  cases b with
  | inl ij =>
    have H := ((C.metricSmooth ij.1 ij.2 (restTimeWrittenSlice τ x) hx).contDiffAt
      (C.isOpen.mem_nhds hx)).differentiableAt (by simp)
    exact (rest_actual_cut_field_same_spatial_derivative (fun y=>C.metric y ij.1 ij.2) _
      (originalRestFlatMetric ij.1 ij.2) τ x H (Filter.EventuallyEq.rfl) a).symm
  | inr b =>
    cases b <;>
      first
      | exact (rest_actual_on_same_slice_spatial_derivative C.electric τ x
          (((C.electricSmooth _ hx).contDiffAt (C.isOpen.mem_nhds hx)).differentiableAt (by simp)) a).symm
      | exact (rest_actual_on_same_slice_spatial_derivative C.magnetic τ x
          (((C.magneticSmooth _ hx).contDiffAt (C.isOpen.mem_nhds hx)).differentiableAt (by simp)) a).symm

#print axioms rest_actual_stationary_twoForm_lower_trace
#print axioms rest_actual_stationary_spatial_jet_same_state
end
end EMClassification.Tod3.RestHarmonic