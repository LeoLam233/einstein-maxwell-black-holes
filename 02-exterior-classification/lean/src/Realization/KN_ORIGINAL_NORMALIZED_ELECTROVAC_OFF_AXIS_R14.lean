import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_ORIGINAL_ROTATION_INPUT_R14
import TOD2_REALIZATION_KN_S0_ACTUAL_OFFSHELL_SEED_EINSTEIN_R12
import integration_tod3.StationaryActualLocalPhysicalOutput

/-! Complete local electrovac of the original normalized KN
off-axis written chart, by the C30R off-shell reverse rotation
with the explicitly chosen regular s=0 primitive. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_original_unit_mass_written_chart_is_exact_electrovac
    (P:Parameters) (M1:P.M=1) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P)) :
    EinsteinMaxwellAt (actualKNWrittenMetric P) (readRealTwo (actualKNWrittenEM P)) y := by
  let O := actualKNPositiveOrientationBox (outer P)
  let U := originalU (actualKNWrittenErnst P)
  let t := Real.pi/2
  have Oo : IsOpen O := (kn_off_axis_actual_box_open_and_convex (outer P)).1
  have P0 := kn_original_produces_actual_offshell_rotation_chart P M1
  have Ue : U=knWrittenComplexU P.spin := funext (kn_actual_written_Ernst_originalU P)
  have rh (z:SpaceTimeModel) (hz:z∈O) : 0<axisRead 1 z :=
    (kn_offshell_actual_written_exterior_positivity P z hz).1
  have C : ∀ i,ContDiffOn ℝ ∞ (fun z=>knSeedOriginalPrimitive P.spin z i) O :=
    fun i z hz=>(kn_seed_original_primitive_actual_smooth P.spin z (rh z hz) i).contDiffWithinAt
  have W (z:SpaceTimeModel) (_:z∈O) :
      knSeedOriginalPrimitive P.spin z 0=1-registeredAngleD U t z := by
    rw [Ue]
    exact kn_seed_original_primitive_normalized_time _ _
  have X (z:SpaceTimeModel) (hz:z∈O) :
      dOne (dChartOne (fun x=>realToComplexSlot (knSeedOriginalPrimitive P.spin x)) z)=
        registeredPrimitiveTheta U (actualKNWrittenCorrected P) (Real.cos t) z := by
    rw [Ue,Real.cos_pi_div_two]
    exact kn_seed_original_primitive_true_curl P.spin z (rh z hz)
  have E : chiAngle (U y) t≠0 := by
    rw [kn_sZero_actual_angle_uses_U,Ue]
    apply Complex.normSq_pos.mp
    rw [(kn_sZero_same_actual_sigma_is_density P y hy).1]
    exact inv_pos.mpr (kn_offshell_actual_written_exterior_positivity P y hy).2.2.2.2
  have Ein := actual_off_shell_prescribed_Einstein_recovers_original O (actualKNWrittenMetric P)
    (actualKNWrittenErnst P) (actualKNWrittenPhi P) (actualKNWrittenEM P)
    (actualKNWrittenCorrected P) P0 (knSeedOriginalPrimitive P.spin) t
    (by rw [Real.cos_pi_div_two];exact zero_ne_one) C W X y hy E
    (kn_sZero_actual_prescribed_rotation_seed_is_Einstein P y hy)
  have MB := actual_readReal_Maxwell_from_dual_closed (actualKNWrittenMetric P) (actualKNWrittenEM P) y
    (fun i j=>((P0.FSmooth i j y hy).contDiffAt (Oo.mem_nhds hy)).differentiableAt (by simp))
    (P0.Fclosed y hy)
    ((show ∀ᶠ z in 𝓝 y,z∈O from Oo.mem_nhds hy).mono fun z hz=>P0.Fdual z hz)
  exact ⟨Ein,MB.1,MB.2⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_unit_mass_written_chart_is_exact_electrovac
