import integration_tod3.RestActualUnitMassStationaryChart
import integration_tod3.RestActualSameADMChargeMassUnits

/-! Units do not silently change the Ernst primitive. The original
Killing exterior derivative, corrected twist and the spatial derivative
of the same normalized imaginary potential all pay exactly one factor
of the true coordinate dilation. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 ConverseGlue Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem rest_mass_actual_dilation_true_time_exterior
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (m : ℝ) (z : SpaceTimeModel) (hz : restActualMassCoordinateDilation m z∈V) :
    restWrittenTimeExterior (restActualMassUnitMetric m C.metric) z=
      m • restWrittenTimeExterior C.metric (restActualMassCoordinateDilation m z) := by
  let D := restActualMassCoordinateDilation m
  let G := restActualMassUnitMetric m C.metric
  have first (a b c : Ix4) : restWrittenMetricFirst G z a b c=
      m*restWrittenMetricFirst C.metric (D z) a b c :=
    rest_mass_actual_dilation_partial_exact m _ z a
      (((C.metricSmooth b c (D z) hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp))
  ext i j
  change restWrittenMetricFirst G z i 0 j-restWrittenMetricFirst G z j 0 i=
      m*(restWrittenMetricFirst C.metric (D z) i 0 j-restWrittenMetricFirst C.metric (D z) j 0 i)
  rw [first,first,mul_sub]

theorem rest_mass_actual_dilation_true_corrected_twist
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (m : ℝ) (z : SpaceTimeModel) (hz : restActualMassCoordinateDilation m z∈V) (i : Ix4) :
    let D := restActualMassCoordinateDilation m
    restActualWrittenCorrectedTwist (restActualMassUnitMetric m C.metric)
      (C.electric ∘ D) (C.magnetic ∘ D) C.orientation z i=
        m*restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation (D z) i := by
  intro D
  let G := restActualMassUnitMetric m C.metric
  let K := restWrittenTimeExterior C.metric
  have Eg := rest_mass_actual_dilation_true_time_exterior C m z hz
  have H : hodgeTwo G (restWrittenTimeExterior G) z=m • hodgeTwo C.metric K (D z) := by
    rw [rest_written_Hodge_point_congr G _ (fun y=>m • (K ∘ D) y) z Eg,rest_written_Hodge_constant_scale]
    rfl
  have aD := rest_mass_actual_dilation_partial_exact m C.electric z i
    (((C.electricSmooth _ hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp))
  have bD := rest_mass_actual_dilation_partial_exact m C.magnetic z i
    (((C.magneticSmooth _ hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp))
  unfold restActualWrittenCorrectedTwist
  change C.orientation*hodgeTwo G (restWrittenTimeExterior G) z 0 i-
      2*((C.electric (D z))*chartPartial (C.magnetic ∘ D) z i-
        (C.magnetic (D z))*chartPartial (C.electric ∘ D) z i)=_
  rw [H,aD,bD,Matrix.smul_apply,smul_eq_mul]
  ring

def RestActualNormalizedTwistOnChart.toActualMassUnits
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ : ℝ}
    (T : RestActualNormalizedTwistOnChart C τ) (m : ℝ) (m0 : 0<m) :
    RestActualNormalizedTwistOnChart (C.toActualMassUnits m m0) (τ/m) := by
  let D := restActualMassCoordinateDilation m
  refine {
    ψ := T.ψ ∘ D
    smooth := T.smooth.comp D.contDiff.contDiffOn (fun _ h=>h)
    normalized := ?_
    sameDifferential := ?_ }
  case refine_2 =>
    intro v hv
    have mTop : Tendsto (fun r : ℝ=>m*r) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro c
      filter_upwards [eventually_ge_atTop (c/m)] with r hr
      exact ((div_le_iff₀ m0).1 hr).trans_eq (mul_comm r m)
    apply ((T.normalized v hv).comp mTop).congr
    intro r
    change T.ψ (restTimeWrittenSlice τ ((m*r) • v))=T.ψ (D (restTimeWrittenSlice (τ/m) (r • v)))
    rw [rest_mass_actual_dilation_of_real_slice m τ m0.ne',smul_smul]
  case refine_1 =>
    intro z hz i
    have d := ((T.smooth (D z) hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
    change chartPartial (T.ψ ∘ D) z i.succ=
      restActualWrittenCorrectedTwist (restActualMassUnitMetric m C.metric)
        (C.electric ∘ D) (C.magnetic ∘ D) C.orientation z i.succ
    rw [rest_mass_actual_dilation_partial_exact m T.ψ z i.succ d,T.sameDifferential (D z) hz i,
      rest_mass_actual_dilation_true_corrected_twist C m z hz i.succ]

theorem rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ : ℝ}
    (T : RestActualNormalizedTwistOnChart C τ) (m : ℝ) (m0 : 0<m) (z : SpaceTimeModel) :
    let U := C.toActualMassUnits m m0
    let Ψ := T.toActualMassUnits m m0
    U.ernst Ψ.ψ z=C.ernst T.ψ (restActualMassCoordinateDilation m z) ∧
      U.complexPotential z=C.complexPotential (restActualMassCoordinateDilation m z) :=
  ⟨rfl,rfl⟩

theorem rest_mass_actual_normalized_chart_has_physical_mass_and_charge_monopoles
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M0 : 0<M)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (x : ℝ→SpaceModel) (radius : ∀ᶠ r in atTop,‖x r‖=r)
    (a : ℝ) (aS : S<a) (a0 : 0<a) :
    let Qe := restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation a
    let Qm := restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation a
    let U := C.toActualMassUnits M M0
    let Ψ := Q.toActualMassUnits M M0
    Tendsto (fun r : ℝ=>(r:ℂ)*(U.ernst Ψ.ψ (restTimeWrittenSlice (τ/M) (x r))-1)) atTop (𝓝 (-2:ℂ)) ∧
      Tendsto (fun r : ℝ=>(r:ℂ)*U.complexPotential (restTimeWrittenSlice (τ/M) (x r)))
        atTop (𝓝 (((Qe:ℂ)-Complex.I*(Qm:ℂ))/(M:ℂ))) := by
  intro Qe Qm U Ψ
  let x₀ := fun r : ℝ=>M • x (r/M)
  have scaleTop : Tendsto (fun r : ℝ=>r/M) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop (c*M)] with r hr
    exact (le_div_iff₀ M0).mpr hr
  have rad0 : ∀ᶠ r in atTop,‖x₀ r‖=r := by
    filter_upwards [scaleTop.eventually radius] with r hr
    change ‖M • x (r/M)‖=r
    rw [norm_smul,Real.norm_of_nonneg M0.le,hr]
    field_simp [M0.ne']
  have T := rest_actual_same_mass_unit_complex_monopole L Q tail M M0 adm x₀ rad0 a aS a0
  have p (r : ℝ) : restActualMassCoordinateDilation M (restTimeWrittenSlice (τ/M) (x r))=
      restTimeWrittenSlice τ (x₀ (M*r)) := by
    rw [rest_mass_actual_dilation_of_real_slice M τ M0.ne']
    change restTimeWrittenSlice τ (M • x r)=restTimeWrittenSlice τ (M • x (M*r/M))
    rw [show M*r/M=r by field_simp [M0.ne']]
  constructor
  · exact T.1.congr (fun r=>by
      have E := (rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields Q M M0
        (restTimeWrittenSlice (τ/M) (x r))).1
      rw [p r] at E
      rw [E])
  · exact T.2.congr (fun r=>by
      have E := (rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields Q M M0
        (restTimeWrittenSlice (τ/M) (x r))).2
      rw [p r] at E
      rw [E])

#print axioms rest_mass_actual_dilation_true_time_exterior
#print axioms rest_mass_actual_dilation_true_corrected_twist
#print axioms RestActualNormalizedTwistOnChart.toActualMassUnits
#print axioms rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields
#print axioms rest_mass_actual_normalized_chart_has_physical_mass_and_charge_monopoles
end
end EMClassification.Tod3.RestHarmonic
