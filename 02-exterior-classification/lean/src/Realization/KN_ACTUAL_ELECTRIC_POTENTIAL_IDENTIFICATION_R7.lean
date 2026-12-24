import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_KILLING_ONE_FORM_R10
import TOD2_REALIZATION_KN_PHYSICAL_SCALING_ACTUAL_CONNECTION_R2
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_DATA_R13

/-! Read the actual pure electric potential and its actual exterior
derivative from the original complex pencil. This uses the same
off-axis original chart (q=-cos θ) and the literal charge factor. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def knOriginalWrittenElectricPotential (P:Parameters) (y:SpaceTimeModel) (i:KIx) : ℝ :=
  -P.charge*axisRead 1 y/(sigma P (axisRead 1 y) (actualKNWrittenS y))*(knWrittenEta P.spin i y).re

def knOriginalWrittenElectricField (P:Parameters) : Cov2 :=
  fun y=>Matrix.of fun i j=>
    chartPartial (fun y=>knOriginalWrittenElectricPotential P y j) y i-
      chartPartial (fun y=>knOriginalWrittenElectricPotential P y i) y j

theorem kn_original_actual_potential_real_is_electric
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P))
    (i:KIx) :
    P.charge*(knWrittenPotential P.spin y i).re=knOriginalWrittenElectricPotential P y i := by
  let r := axisRead 1 y
  let a := P.spin
  let x := -axisRead 2 y
  let s := actualKNWrittenS y
  have r0 : 0<r := (kn_offshell_actual_written_exterior_positivity P y hy).1
  have H : knNormalizedDensity r a x=(sigma P r s)⁻¹ := by
    unfold knNormalizedDensity sigma radialA s actualKNWrittenS a x
    congr 1
    ring
  have U : (knWrittenComplexU a y).re=r*(sigma P r s)⁻¹ := by
    rw [kn_actual_written_positive_oriented_U_read,(kn_offshell_original_inverse_and_density r a x r0).1,H]
  have e : (knWrittenEta a i y).im=0 := by
    rw [kn_actual_written_eta_read_positive_angle]
    let η := knEta a (-axisRead 2 y) i
    have h : star η=η := by unfold η;fin_cases i <;> simp [knEta,knCot]
    have I := congrArg Complex.im h
    change -η.im=η.im at I
    change η.im=0
    linarith only [I]
  have X : knWrittenAngularX y=(x:ℂ) := (kn_actual_written_angular_X_read_and_dSlot y i).1
  unfold knWrittenPotential knOriginalWrittenElectricPotential
  change P.charge*(-knWrittenComplexU a y*knWrittenEta a i y-
    Complex.I*knWrittenAngularX y*knCot 3 i).re= -P.charge*r/(sigma P r s)*(knWrittenEta a i y).re
  rw [X]
  by_cases hi:i=3
  · subst i
    simp [knCot,Complex.mul_re,U,e,div_eq_mul_inv]
    ring
  · simp [knCot,hi,Complex.mul_re,U,e,div_eq_mul_inv]
    ring

theorem kn_original_written_pencil_real_is_electric_curvature
    (P:Parameters) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    readRealTwo (actualKNWrittenEM P) y=knOriginalWrittenElectricField P y := by
  have O := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have r0 := (kn_offshell_actual_written_exterior_positivity P y hy).1
  have E (j:KIx) : (fun z=>P.charge*(knWrittenPotential P.spin z j).re)=ᶠ[𝓝 y]
      (fun z=>knOriginalWrittenElectricPotential P z j) :=
    (show ∀ᶠ z in 𝓝 y,z∈actualKNPositiveOrientationBox (outer P) from O.mem_nhds hy).mono
      fun z hz=>kn_original_actual_potential_real_is_electric P z hz j
  have Eq (i j:KIx) : chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) y i=
      P.charge*(dSlot (fun z=>knWrittenPotential P.spin z j) y i).re := by
    have h := (kn_actual_written_potential_is_smooth P.spin y r0 j).differentiableAt (by simp)
    have hR : DifferentiableAt ℝ (fun z=>(knWrittenPotential P.spin z j).re) y :=
      (Complex.reCLM.hasFDerivAt.comp y h.hasFDerivAt).differentiableAt
    have C := kn_scaling_actual_chart_partial (fun z=>(knWrittenPotential P.spin z j).re)
      y P.charge i hR
    unfold chartPartial at *
    rw [(E j).symm.fderiv_eq,C]
    exact congrArg (fun z:ℝ=>P.charge*z)
      (kn_actual_written_complex_re_derivative (fun z=>knWrittenPotential P.spin z j) y i h)
  ext i j
  change (scaleForm (P.charge:ℂ) (actualKNWrittenPencil P.spin y) i j).re=
    chartPartial (fun z=>knOriginalWrittenElectricPotential P z j) y i-
      chartPartial (fun z=>knOriginalWrittenElectricPotential P z i) y j
  rw [Eq,Eq]
  unfold scaleForm actualKNWrittenPencil dOne dChartOne
  simp [Complex.mul_re,mul_sub]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_actual_potential_real_is_electric
#print axioms EMClassification.KNConverse.kn_original_written_pencil_real_is_electric_curvature
