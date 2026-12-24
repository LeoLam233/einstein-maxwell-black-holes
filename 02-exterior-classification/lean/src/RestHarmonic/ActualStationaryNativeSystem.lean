import integration_tod3.RestActualStationaryChartBook
import integration_tod3.RestActualAnnularHessianAbsorb

/-! All 18 written components of the same stationary
Einstein–Maxwell solution satisfy one genuine spatial
elliptic principal matrix, and one native quadratic
right-hand side built from their own first derivatives. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4 StationaryRicci ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualPhysicalBilinearSlot (G : Matrix Ix4 Ix4 ℝ) (s : ℝ)
    (k : RestPhysicalComponent) : RestJetBilinear :=
  Sum.elim (fun ij=>restBilinearPhysicalEinstein G s ij.1 ij.2)
    (restBilinearPhysicalPotential G s) k

def RestActualStationaryChart.actualQuadratic {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (k : RestPhysicalComponent) (x : SpaceModel) : ℝ :=
  let G := C.metric (restTimeWrittenSlice τ x)
  let p (i : RestSpatialJetIndex) := graphDir (endUnitAxis i.1) (C.state τ i.2) x
  ∑ i,∑ j,restActualPhysicalBilinearSlot G C.orientation k (restSpatialJetUnit i) (restSpatialJetUnit j)*p i*p j

theorem rest_actual_stationary_chart_native_principal
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V)
    (k : RestPhysicalComponent) :
    let z := restTimeWrittenSlice τ x
    let P := restJointActualFirstJet C.metric C.electric C.magnetic z
    (∑ a : Ix3,∑ b : Ix3,C.principal τ x a b*graphCoreHessian (C.state τ k) x a b)=
      restActualPhysicalBilinearSlot (C.metric z) C.orientation k P P := by
  let z := restTimeWrittenSlice τ x
  let U := (restTimeWrittenSlice τ) ⁻¹' V
  have hU : IsOpen U := C.isOpen.preimage (rest_true_time_slice_continuous τ)
  have hM : MapsTo (restTimeWrittenSlice τ) U V := fun _ y=>y
  have Ne : ∀ᶠ y in 𝓝 z,y∈V := C.isOpen.mem_nhds hx
  have hG (y : SpaceTimeModel) (hy : y∈V) (a b : Ix4) :
      ContDiffAt ℝ ∞ (fun w=>C.metric w a b) y :=
    (C.metricSmooth a b y hy).contDiffAt (C.isOpen.mem_nhds hy)
  have hdet : IsUnit (C.metric z).det := isUnit_iff_ne_zero.mpr (C.negativeDet z hx).ne
  have hFar (a b : Ix4) :
      restFaradayFirstLinear (C.metric z) C.orientation a b
        (restJointActualFirstJet C.metric C.electric C.magnetic z)=C.faraday z a b :=
    rest_actual_Faraday_first_linear_read C.metric C.faraday C.electric C.magnetic z C.orientation C.sign
      (C.negativeDet z hx) (C.timelike z hx) (C.symmetric z) (C.skew z hx)
      (fun d=>C.electricRead z hx d.succ) (fun d=>C.magneticRead z hx d.succ) a b
  cases k with
  | inl ij =>
    have E := rest_actual_written_harmonic_Einstein_from_physical_density C.metric C.faraday z ij.1 ij.2
      (Ne.mono hG) C.symmetric (Ne.mono C.negativeDet) (Ne.mono C.harmonicDensity) (C.physical z hx)
    rw [rest_written_stationary_principal_is_spatial C.metric z
      (fun a b=>(hG z hx a b).of_le (by simp)) (Ne.mono C.stationaryMetric)] at E
    have H (a b : Ix3) : graphCoreHessian (C.state τ (Sum.inl ij)) x a b=
        restWrittenMetricSecond C.metric z a.succ b.succ ij.1 ij.2 :=
      rest_actual_same_scalar_cartesian_Hessian (fun y=>C.metric y ij.1 ij.2) _
        (originalRestFlatMetric ij.1 ij.2) τ x U V hU C.isOpen hx hM (fun _ _=>rfl)
        (fun y hy=>(hG y hy ij.1 ij.2).of_le (by simp)) a b
    simp_rw [H]
    exact E.trans (rest_bilinear_charge_Einstein_reads_physical_source C.metric C.faraday
      C.electric C.magnetic z C.orientation ij.1 ij.2 (hG z hx) hdet hFar).symm
  | inr m =>
    let φ := C.potential m
    let B := C.twoForm m
    have hφ (y : SpaceTimeModel) (hy : y∈V) : ContDiffAt ℝ 2 φ y :=
      (((rest_actual_stationary_potential_smooth C m) y hy).contDiffAt (C.isOpen.mem_nhds hy)).of_le (by simp)
    have hT : (fun y=>chartPartial φ y 0)=ᶠ[𝓝 z] (fun _=>0) := Ne.mono (fun y hy=>by
      change chartPartial (C.potential m) y 0=0
      rw [rest_actual_stationary_potential_reads_form C m y hy 0]
      linarith only [rest_actual_stationary_twoForm_skew C m y hy 0 0])
    have E := rest_actual_Maxwell_potential_harmonic_principal C.metric B φ z
      (Ne.mono (fun y hy=>rest_actual_stationary_potential_reads_form C m y hy))
      (Ne.mono (fun y hy=>rest_actual_stationary_twoForm_skew C m y hy))
      (rest_actual_stationary_twoForm_lower_trace C m z hx)
      (rest_actual_harmonic_lower_from_same_density C.metric z (hG z hx) C.symmetric
        (C.negativeDet z hx) (C.harmonicDensity z hx))
    rw [rest_scalar_stationary_principal_is_spatial C.metric φ z (hφ z hx) hT] at E
    have H (a b : Ix3) : graphCoreHessian (C.state τ (Sum.inr m)) x a b=
        restWrittenScalarSecond φ z a.succ b.succ :=
      rest_actual_same_scalar_cartesian_Hessian φ _ 0 τ x U V hU C.isOpen hx hM
        (fun y _=>show φ (restTimeWrittenSlice τ y)=φ (restTimeWrittenSlice τ y)-0 by rw [sub_zero]) hφ a b
    simp_rw [H]
    exact E.trans (rest_bilinear_potential_reads_same_physical_source C.metric C.faraday
      C.electric C.magnetic z C.orientation m hFar).symm

theorem rest_actual_stationary_chart_same_quadratic_system
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V)
    (k : RestPhysicalComponent) :
    actualNewtonMatrixContraction (fun y a b=>C.principal τ y a b) (graphCoreHessian (C.state τ k)) x=
      C.actualQuadratic τ k x := by
  let z := restTimeWrittenSlice τ x
  have E := rest_actual_stationary_chart_native_principal C τ x hx k
  dsimp only at E
  rw [←rest_spatial_FirstJet_reads_original_stationary_field C.metric C.electric C.magnetic z
    (C.stationaryMetric z hx),rest_actual_bilinear_sum_of_spatial_jet_slots] at E
  have J : restSpatialJointActualRead C.metric C.electric C.magnetic (restTimeWrittenSlice τ x)=
      (fun i=>graphDir (endUnitAxis i.1) (C.state τ i.2) x) :=
    funext (rest_actual_stationary_spatial_jet_same_state C τ x hx)
  rw [J] at E
  exact E

#print axioms rest_actual_stationary_chart_native_principal
#print axioms rest_actual_stationary_chart_same_quadratic_system
end
end EMClassification.Tod3.RestHarmonic