import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_METRIC_REGULAR_R10
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_DENSITY_ETA_FIRST_JET_R5
import TOD2_REALIZATION_KN_OFFSHELL_NORMALIZED_KILLING_ROW_R2
import TOD2_REALIZATION_KN_OFFSHELL_POSITIVE_CHART_PENCIL_VALUE_R7

/-! Actual unit-mass KN Killing one-form and its regularity.
The unadorned S³ coordinate stationary vector is really ∂τ.
The formula is written in the exact same positive original chart. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def knWrittenTScalar (β:ℝ) (y:SpaceTimeModel) : ℂ :=
  Complex.ofReal (2*axisRead 1 y-β^2)

def knWrittenT0 (a β:ℝ) (y:SpaceTimeModel) (i:KIx) : ℂ :=
  -knCot 0 i+knWrittenTScalar β y*knWrittenDensityEta a y i

theorem kn_actual_T_scalar_written_derivative (β:ℝ) (y:SpaceTimeModel) (i:KIx) :
    DifferentiableAt ℝ (knWrittenTScalar β) y ∧
      dSlot (knWrittenTScalar β) y i=2*knCot 1 i := by
  let L : SpaceTimeModel→L[ℝ]ℂ := (2:ℂ) • Complex.ofRealCLM.comp (axisRead 1)
  have e : (fun z=>L z-(β:ℂ)^2)=knWrittenTScalar β := by
    funext z
    change 2*((axisRead 1 z:ℝ):ℂ)-(β:ℂ)^2=Complex.ofReal (2*axisRead 1 z-β^2)
    push_cast
    rfl
  have D := L.hasFDerivAt.sub (hasFDerivAt_const ((β:ℂ)^2) y)
  change HasFDerivAt (fun z=>L z-(β:ℂ)^2) _ y at D
  rw [e] at D
  refine ⟨D.differentiableAt,?_⟩
  unfold dSlot
  rw [D.fderiv,sub_zero]
  change 2*((axisRead 1 (eAxis i):ℝ):ℂ)=2*knCot 1 i
  by_cases h:i=1
  · subst i
    simp [knCot,axisRead,eAxis]
  · simp [knCot,axisRead,eAxis,h,Ne.symm h]

theorem kn_actual_T_zero_is_true_lowered_stationary
    (P:Parameters) (M1:P.M=1) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P))
    (i:KIx) :
    writtenStationaryY (actualKNWrittenMetric P) y i=(knWrittenT0 P.spin P.charge y i).re := by
  let r := axisRead 1 y
  let s := actualKNWrittenS y
  let σ := sigma P r s
  have pos := kn_offshell_actual_written_exterior_positivity P y hy
  have D : knNormalizedDensity r P.spin (-axisRead 2 y)=σ⁻¹ := by
    unfold knNormalizedDensity σ sigma radialA s actualKNWrittenS
    congr 1
    ring
  change knSamePhysicalMetric (radialA P r) P.spin s (radialDelta P r) σ 0 i=_
  rw [kn_offshell_normalized_original_true_killing_row P M1 r s pos.2.2.2.2.ne']
  unfold knWrittenT0 knWrittenTScalar knWrittenDensityEta
  rw [kn_actual_written_density_value P.spin y pos.1,D,kn_actual_written_eta_read_positive_angle]
  simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  change -(if i=0 then 1 else 0)+(2*r-P.charge^2)*(σ⁻¹*knOrientedPhaseCoframe (radialA P r) P.spin s 0 i)=_
  fin_cases i <;>
    simp [knCot,knEta,knOrientedPhaseCoframe,Complex.mul_re,Complex.sub_re,
      -Complex.ofReal_pow,σ,r,s,actualKNWrittenS]

theorem kn_actual_written_complex_re_derivative
    (A:SpaceTimeModel→ℂ) (x:SpaceTimeModel) (i:KIx)
    (D:DifferentiableAt ℝ A x) :
    chartPartial (fun y=>(A y).re) x i=(dSlot A x i).re := by
  have R := Complex.reCLM.hasFDerivAt.comp x D.hasFDerivAt
  change HasFDerivAt (fun y=>(A y).re) _ x at R
  unfold chartPartial dSlot
  rw [R.fderiv]
  rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_T_scalar_written_derivative
#print axioms EMClassification.KNConverse.kn_actual_T_zero_is_true_lowered_stationary
#print axioms EMClassification.KNConverse.kn_actual_written_complex_re_derivative
