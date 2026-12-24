import integration_tod3.RestActualPositiveMassWrittenDilation
import integration_tod3.RestActualKomarRestScaleTransport

/-! The original harmonic stationary chart remains the same actual
chart after change of mass units: check all tensor, gauge and
Maxwell-potential slots, not just the two far monopoles. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 ConverseGlue Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem rest_mass_actual_dilation_density_slot_smooth
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (z : SpaceTimeModel) (hz : z∈V) (i j : Ix4) :
    DifferentiableAt ℝ (fun w=>originalHarmonicDensityInverse C.metric w i j) z := by
  let g := C.metric
  have S (a b : Ix4) : ContDiffAt ℝ ∞ (fun w=>g w a b) z :=
    ((C.metricSmooth a b) z hz).contDiffAt (C.isOpen.mem_nhds hz)
  have det := converse_actual_full_matrix_det_smooth g z S
  have near : ∀ᶠ w in 𝓝 z,(g w).det<0 := det.continuousAt.eventually (Iio_mem_nhds (C.negativeDet z hz))
  have E : chartVolumeDensity g=ᶠ[𝓝 z](fun w=>Real.sqrt (-(g w).det)) := near.mono
    (fun w h=>by unfold chartVolumeDensity; rw [abs_of_neg h])
  have J : DifferentiableAt ℝ (chartVolumeDensity g) z :=
    ((det.neg.sqrt (neg_pos.mpr (C.negativeDet z hz)).ne').differentiableAt (by simp)).congr_of_eventuallyEq E
  have I := (converse_actual_full_matrix_inverse_smooth g z S
    (isUnit_iff_ne_zero.mpr (C.negativeDet z hz).ne) i j).differentiableAt (by simp)
  exact J.mul I

theorem rest_mass_actual_dilated_same_signed_dual
    (m σ : ℝ) (g F : Cov2) (z : SpaceTimeModel) :
    restWrittenSignedDual σ (restActualMassUnitMetric m g) (restActualMassUnitMaxwell m F) z=
      m • restWrittenSignedDual σ g F (restActualMassCoordinateDilation m z) := by
  let d := restActualMassCoordinateDilation m
  let G := restActualMassUnitMetric m g
  change restWrittenSignedDual σ G (fun y=>m • (F ∘ d) y) z=_
  rw [rest_mass_actual_signed_hodge_source_constant]
  rfl

def RestActualStationaryChart.toActualMassUnits
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (m : ℝ) (m0 : 0<m) :
    RestActualStationaryChart (restActualMassCoordinateDilation m ⁻¹' V) := by
  let D := restActualMassCoordinateDilation m
  let G := restActualMassUnitMetric m C.metric
  let F := restActualMassUnitMaxwell m C.faraday
  let V' := D ⁻¹' V
  have maps : MapsTo D V' V := fun _ hz=>hz
  have comp (u : SpaceTimeModel→ℝ) (hu : ContDiffOn ℝ ∞ u V) :
      ContDiffOn ℝ ∞ (u ∘ D) V' := hu.comp D.contDiff.contDiffOn maps
  have D' (u : SpaceTimeModel→ℝ) (h : ContDiffOn ℝ ∞ u V) (z : SpaceTimeModel) (hz : z∈V') :
      DifferentiableAt ℝ u (D z) :=
    ((h (D z) (maps hz)).contDiffAt (C.isOpen.mem_nhds (maps hz))).differentiableAt (by simp)
  refine {
    isOpen := C.isOpen.preimage D.continuous
    metric := G
    faraday := F
    electric := C.electric ∘ D
    magnetic := C.magnetic ∘ D
    orientation := C.orientation
    sign := C.sign
    metricSmooth := fun i j=>comp _ (C.metricSmooth i j)
    fieldSmooth := fun i j=>contDiffOn_const.mul (comp _ (C.fieldSmooth i j))
    electricSmooth := comp _ C.electricSmooth
    magneticSmooth := comp _ C.magneticSmooth
    symmetric := fun z=>C.symmetric (D z)
    negativeDet := fun z hz=>C.negativeDet (D z) (maps hz)
    timelike := fun z hz=>C.timelike (D z) (maps hz)
    LorentzFrame := fun z hz=>C.LorentzFrame (D z) (maps hz)
    stationaryMetric := ?_
    skew := ?_
    electricRead := ?_
    magneticRead := ?_
    harmonicDensity := ?_
    physical := rest_mass_actual_true_physical_unit_fields_are_same_EinsteinMaxwell
      m m0 C.metric C.faraday V C.isOpen C.metricSmooth C.fieldSmooth C.symmetric ?_ C.negativeDet C.physical }
  · intro z hz i j
    change chartPartial ((fun y=>C.metric y i j) ∘ D) z 0=0
    rw [rest_mass_actual_dilation_partial_exact m _ z 0 (D' _ (C.metricSmooth i j) z hz)]
    exact (mul_eq_zero.mpr (Or.inr (C.stationaryMetric (D z) (maps hz) i j)))
  · intro z hz i j
    change m*C.faraday (D z) i j= -(m*C.faraday (D z) j i)
    rw [C.skew (D z) (maps hz) i j,mul_neg]
  · intro z hz i
    rw [rest_mass_actual_dilation_partial_exact m C.electric z i (D' _ C.electricSmooth z hz),
      C.electricRead (D z) (maps hz)]
    rfl
  · intro z hz i
    rw [rest_mass_actual_dilation_partial_exact m C.magnetic z i (D' _ C.magneticSmooth z hz),
      C.magneticRead (D z) (maps hz),
      rest_mass_actual_dilated_same_signed_dual m C.orientation C.metric C.faraday z]
    rfl
  · intro z hz j
    have P (i : Ix4) : chartPartial (fun y=>originalHarmonicDensityInverse G y i j) z i=
        m*chartPartial (fun y=>originalHarmonicDensityInverse C.metric y i j) (D z) i :=
      rest_mass_actual_dilation_partial_exact m _ z i
        (rest_mass_actual_dilation_density_slot_smooth C (D z) (maps hz) i j)
    simp only [P,←Finset.mul_sum,C.harmonicDensity (D z) (maps hz) j,mul_zero]
  · intro y hy
    ext i j
    exact C.skew y hy j i

#print axioms rest_mass_actual_dilation_density_slot_smooth
#print axioms rest_mass_actual_dilated_same_signed_dual
#print axioms RestActualStationaryChart.toActualMassUnits
end
end EMClassification.Tod3.RestHarmonic
