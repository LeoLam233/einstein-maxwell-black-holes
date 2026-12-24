import TOD2_FORWARD_KN_ACTUAL_A_SINGLE_FULLY_MEASURED_PAIRED_FRAME_TIES_BOTH_ERNST_SCALARS_THE_GENUINE_SHIFT_AND_THE_ENTIRE_NATIVE_SECOND_FUNDAMENTAL_FORM_TO_ITS_ZERO_COST_M42
import TOD2_FORWARD_KN_ACTUAL_ZERO_ROTATION_PRICE_PROMOTES_THE_REAL_NATIVE_STATIC_ADM_METRIC_TO_AN_ENTIRE_ORIGINAL_OPEN_SPACETIME_GERM_AND_PRESERVES_THE_SINGLE_FIELD_EINSTEIN_EQUATION_M52
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci ChartCovariance PairedGeometry EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
local notation "E" => SpaceTimeModel

theorem kn_actual_on_one_original_stationary_Gauss_room_the_full_paired_Maxwell_measurement_and_its_real_zero_budget_are_invariant_under_true_time_translates
    (O:Set E) (op:IsOpen O) (G A B:Cov2) (C:E→SpinRealMatrix) (V₁ V₂:E→ℂ) (s:ℝ)
    (Gd:∀i j,DifferentiableOn ℝ (fun z=>G z i j) O)
    (Gs:∀i j,translationInvariantOn (eAxis 0) (fun z=>G z i j) O)
    (As:∀i j,translationInvariantOn (eAxis 0) (fun z=>A z i j) O)
    (Bs:∀i j,translationInvariantOn (eAxis 0) (fun z=>B z i j) O)
    (Cs:∀i j,translationInvariantOn (eAxis 0) (fun z=>C z i j) O)
    (a:translationInvariantOn (eAxis 0) V₁ O) (b:translationInvariantOn (eAxis 0) V₂ O)
    (t:ℝ) (y:E) (hy:y∈O) (ht:y+t • eAxis 0∈O):
    knActualFullyMeasuredPhysicalGaussAt G A B C s V₁ V₂ y →
    knActualFullyMeasuredPhysicalGaussAt G A B C s V₁ V₂ (y+t • eAxis 0):=by
  intro pay
  let z:=y+t • eAxis 0
  have g:G z=G y:=by ext i j;exact Gs i j t y hy ht
  have aa:A z=A y:=by ext i j;exact As i j t y hy ht
  have bb:B z=B y:=by ext i j;exact Bs i j t y hy ht
  have cc:C z=C y:=by ext i j;exact Cs i j t y hy ht
  have e:V₁ z=V₁ y:=a t y hy ht
  have f:V₂ z=V₂ y:=b t y hy ht
  have shap:knActualNativeOriginalSliceCoordinateShape G z=knActualNativeOriginalSliceCoordinateShape G y:=by
    ext i j
    have cd:=actual_stationary_christoffel_invariant G O op Gs Gd 0 i.succ j.succ t y hy ht
    change christoffel G z 0 i.succ j.succ=christoffel G y 0 i.succ j.succ at cd
    simp only [knActualNativeOriginalSliceCoordinateShape,restMassTrueGraphLapse,cd,g]
  change knActualFullyMeasuredPhysicalGaussAt G A B C s V₁ V₂ z
  unfold knActualFullyMeasuredPhysicalGaussAt
  simp only [restMassTrueGraphLapse,restMassTrueGraphNormal,actualRecoveryTrueProductShift,
    SwitchedFlux.actualPairElectricWritten,SwitchedFlux.actualPairMagneticWritten,shap,g,cc,aa,bb,e,f]
  exact pay

theorem kn_actual_the_single_true_spatial_section_supplies_the_whole_stationary_Gauss_measurement_on_its_actual_open_tube_without_reapplying_a_spinor_equality_off_the_section
    (O:Set E) (op:IsOpen O) (G A B:Cov2) (C:E→SpinRealMatrix) (V₁ V₂:E→ℂ) (s t:ℝ)
    (Gd:∀i j,DifferentiableOn ℝ (fun z=>G z i j) O)
    (Gs:∀i j,translationInvariantOn (eAxis 0) (fun z=>G z i j) O)
    (As:∀i j,translationInvariantOn (eAxis 0) (fun z=>A z i j) O)
    (Bs:∀i j,translationInvariantOn (eAxis 0) (fun z=>B z i j) O)
    (Cs:∀i j,translationInvariantOn (eAxis 0) (fun z=>C z i j) O)
    (a:translationInvariantOn (eAxis 0) V₁ O) (b:translationInvariantOn (eAxis 0) V₂ O):
    let σ:=restTimeWrittenSlice t
    let W:=O∩(σ∘actualRecoveryProductSpace)⁻¹' O
    (∀x:SpaceModel,σ x∈O→knActualFullyMeasuredPhysicalGaussAt G A B C s V₁ V₂ (σ x)) →
    IsOpen W ∧ ∀z∈W,knActualFullyMeasuredPhysicalGaussAt G A B C s V₁ V₂ z:=by
  intro σ W cut
  have sc:Continuous σ:=continuous_iff_continuousAt.mpr (fun x=>(rest_time_written_slice_hasFDerivAt t x).continuousAt)
  refine ⟨op.inter (op.preimage (sc.comp actualRecoveryProductSpace.continuous)),?_⟩
  intro z hz
  let y:=σ (actualRecoveryProductSpace z)
  have trans:y+(z 0-t) • eAxis 0=z:=kn_actual_every_spacetime_point_is_a_true_time_translate_of_its_projected_original_section t z
  have ht:y+(z 0-t) • eAxis 0∈O:=trans.symm ▸ hz.1
  have result:=kn_actual_on_one_original_stationary_Gauss_room_the_full_paired_Maxwell_measurement_and_its_real_zero_budget_are_invariant_under_true_time_translates O op G A B C V₁ V₂ s Gd Gs As Bs Cs a b (z 0-t) y hz.2 ht (cut _ hz.2)
  rwa [trans] at result

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_one_original_stationary_Gauss_room_the_full_paired_Maxwell_measurement_and_its_real_zero_budget_are_invariant_under_true_time_translates
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_true_spatial_section_supplies_the_whole_stationary_Gauss_measurement_on_its_actual_open_tube_without_reapplying_a_spinor_equality_off_the_section
