import TOD2_REALIZATION_KN_CHARGE_PHASE_NORMALIZATION_R2
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_PENCIL_SELF_DUAL_R11
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_PENCIL_REGULAR_AND_EQUATIONS_R6

/-! C30R L5499–L5509. The original duality rotation preserves
the actual equations and reinstates both signed model charge
coefficients in exactly the orientation of the written chart. -/
namespace EMClassification.KNConverse
open Set Filter Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def knPhysicalDyonicParameters
    (M a Qe Qm:ℝ) (M0:0<M) (sub:a^2+Qe^2+Qm^2≤M^2) : Parameters where
  M := M
  spin := a
  charge := physicalTotalKNCharge Qe Qm
  mass_pos := M0
  subextreme := by rw [physical_total_charge_squared];linarith only [sub]

def knDyonicOriginalWrittenFaraday (P:Parameters) (Qe Qm:ℝ) : Cov2 :=
  readRealTwo fun z=>scaleForm (physicalKNChargePhase Qe Qm) (actualKNWrittenEM P z)

theorem kn_original_phase_restores_both_signed_field_coefficients
    (M a Qe Qm:ℝ) (M0:0<M) (sub:a^2+Qe^2+Qm^2≤M^2)
    (z:SpaceTimeModel) (i j:KIx) :
    let P := knPhysicalDyonicParameters M a Qe Qm M0 sub
    knDyonicOriginalWrittenFaraday P Qe Qm z i j =
      Qe*(actualKNWrittenPencil a z i j).re+Qm*(actualKNWrittenPencil a z i j).im := by
  let Q := physicalTotalKNCharge Qe Qm
  let q := physicalKNChargePhase Qe Qm
  let C := actualKNWrittenPencil a z i j
  obtain ⟨_,E,B⟩ := physical_KN_charge_phase_has_unit_norm_and_prescribed_pair Qe Qm
  change (q*((Q:ℂ)*C)).re=Qe*C.re+Qm*C.im
  rw [Complex.mul_re,Complex.mul_re,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  linear_combination (C.re)*E+(C.im)*B

theorem kn_original_same_metric_dyonic_electrovac_of_pure_model
    (P:Parameters) (Qe Qm:ℝ) (z:SpaceTimeModel)
    (hz:z∈actualKNPositiveOrientationBox (outer P))
    (E:EinsteinMaxwellAt (actualKNWrittenMetric P) (readRealTwo (actualKNWrittenEM P)) z) :
    EinsteinMaxwellAt (actualKNWrittenMetric P) (knDyonicOriginalWrittenFaraday P Qe Qm) z := by
  let H := actualKNWrittenEM P
  let G := actualKNWrittenMetric P
  obtain ⟨N,J,J0,JG⟩ := kn_offshell_actual_written_metric_lorentz P z hz
  have U : IsUnit (G z).det := isUnit_iff_ne_zero.mpr N.ne
  have A : skew (H z) := (kn_actual_original_ernst_maxwell_alternating_and_closed P z hz).2.1
  have C : dTwo (dChartTwo H z)=0 := (kn_actual_original_ernst_maxwell_alternating_and_closed P z hz).2.2.2
  have D (i j:KIx) : DifferentiableAt ℝ (fun y=>H y i j) z :=
    (contDiffAt_const.mul (kn_actual_original_pencil_is_smooth P z hz i j)).differentiableAt (by simp)
  have O := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have Sd : ∀ᶠ y in 𝓝 z,IsWrittenSelfDual G H y :=
    (show ∀ᶠ y in 𝓝 z,y∈actualKNPositiveOrientationBox (outer P) from O.mem_nhds hz).mono
      (fun y hy=>(kn_offshell_actual_Ernst_and_EM_self_dual P y hy).2)
  exact kn_native_unit_complex_phase_preserves_true_electrovac G H z J J0 JG U A D C Sd E _
    (physical_KN_charge_phase_has_unit_norm_and_prescribed_pair Qe Qm).1

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_phase_restores_both_signed_field_coefficients
#print axioms EMClassification.KNConverse.kn_original_same_metric_dyonic_electrovac_of_pure_model
