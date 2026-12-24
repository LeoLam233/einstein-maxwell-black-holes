import TOD2_FORWARD_KN_ACTUAL_THE_PHASED_COMPLEX_POTENTIAL_AND_ITS_RATIO_ON_THE_TRUE_ORIGINAL_SECTION_ARE_INDEPENDENT_OF_THE_KILLING_CLOCK_AND_ARE_READ_BY_THE_SAME_REAL_ADM_HARMONIC_TAIL_FIELDS_M89
import integration_tod3.RestActualOriginalReceiptMassUnits
import integration_tod3.RecoveryActualOuterOrthogonalLimit
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_any_constant_value_of_the_same_original_phase_normalized_charge_ratio_is_the_ordered_pair_of_its_two_genuine_signed_far_fluxes_divided_by_its_actual_unscaled_ADM_mass
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s) (c k:ℂ)
    (constant:∀p∈H.outside,knActualOriginalChargeRatioAt H D c p=k):
    let C:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    k=c*Q ∧ (c=restActualChargeNormalizingPhase Q→k=(Real.sqrt (Complex.normSq Q):ℂ)):=by
  intro C Qe Qm Q
  let x:=fun r:ℝ=>r • endUnitAxis 0
  have rad:∀ᶠ r:ℝ in atTop,‖x r‖=r:=by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    simp only [x,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,actual_recovery_end_axis_norm,mul_one]
  let y:=fun r=>restTimeWrittenSlice τ (x r)
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let U:=fun r:ℝ=>(1-C.ernst ψ (y r))/2
  let Φ:=fun r:ℝ=>C.complexPotential (y r)
  let z:=fun r=>restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (y r)
  let μ:=D.sameADMMass
  have nn:(μ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr mp.ne'
  obtain ⟨mass,charge⟩:=rest_mass_actual_receipt_true_mass_and_both_charges_monopoles H τ D s sc sp x rad
  have ru:Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 (μ:ℂ)):=by
    have L:=mass.div_const (-2:ℂ)
    rw [show (-2*(D.sameADMMass:ℂ))/(-2:ℂ)=(D.sameADMMass:ℂ) by ring] at L
    exact L.congr (fun r=>by change (r:ℂ)*(C.ernst ψ (y r)-1)/(-2)=(r:ℂ)*((1-C.ernst ψ (y r))/2);ring)
  have lim:Tendsto (fun r:ℝ=>(c*((r:ℂ)*Φ r))/((r:ℂ)*U r)) atTop (𝓝 (c*Q)):=by
    have eq:c*Q=(c*((Qe:ℂ)-Complex.I*(Qm:ℂ)))/(μ:ℂ):=by change c*(_/(_ : ℂ))=(c*_)/_;ring
    rw [eq]
    exact ((charge.const_mul c).div ru nn).congr (fun _=>rfl)
  have id:(fun r:ℝ=>(c*((r:ℂ)*Φ r))/((r:ℂ)*U r))=ᶠ[atTop](fun _=>k):=by
    filter_upwards [rad,eventually_gt_atTop (max D.productRadius 0)] with r hr large
    have far:D.productRadius<‖x r‖:=hr.symm ▸ (le_max_left ..).trans_lt large
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ((le_max_right D.productRadius 0).trans_lt large).ne'
    obtain ⟨inside,e,b⟩:=kn_actual_the_same_raw_time_normalized_electric_magnetic_pair_and_genuine_Ernst_are_registered_on_the_original_harmonic_tail_before_selecting_the_charge_phase H τ D (x r) far
    have eq:=constant (z r) inside
    change c*knActualOriginalCoulombPotentialAt H D (z r)/((1-knActualRawPhysicalMarkedErnst H D (z r))/2)=k at eq
    change C.complexPotential (y r)=knActualOriginalCoulombPotentialAt H D (z r) at e
    change C.ernst ψ (y r)=knActualRawPhysicalMarkedErnst H D (z r) at b
    rw [←e,←b] at eq
    calc
      _ = c*Φ r/U r := by rw [mul_left_comm c (r:ℂ),mul_div_mul_left _ _ rn]
      _ = k := eq
  have val:k=c*Q:=tendsto_nhds_unique tendsto_const_nhds (lim.congr' id)
  exact ⟨val,fun hc=>by rw [val,hc];exact (rest_mass_actual_single_phase_normalizes_signed_charge Q).2⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_any_constant_value_of_the_same_original_phase_normalized_charge_ratio_is_the_ordered_pair_of_its_two_genuine_signed_far_fluxes_divided_by_its_actual_unscaled_ADM_mass
