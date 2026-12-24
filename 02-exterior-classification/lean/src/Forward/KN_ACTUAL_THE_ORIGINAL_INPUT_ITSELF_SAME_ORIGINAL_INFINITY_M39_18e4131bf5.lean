import integration_tod3.RestActualOriginalReceiptMassUnits
import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_SOURCE_DUALITY_ANGLE_BOTH_MAKES_PHI_OVER_U_REAL_AND_RETURNS_THE_TWO_TRUE_SIGNED_ORIGINAL_FLUXES_IN_THE_PUBLISHED_PARAMETERS_M38
import integration_tod3.RecoveryActualPrescribedTrueProductRotation

/-! One H, one marked physical infinity, its single true duality angle,
both signed original fluxes, and the constant of the first potential. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryTransform StationaryRicci KNConverse
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_original_normalized_Ernst_and_Maxwell_monopoles_give_the_ungauged_ratio_at_infinity
    (Er Φ:ℝ→ℂ) (β:ℝ)
    (e:Tendsto (fun r:ℝ=>(r:ℂ)*(Er r-1)) atTop (𝓝 (-2:ℂ)))
    (f:Tendsto (fun r:ℝ=>(r:ℂ)*Φ r) atTop (𝓝 (β:ℂ))):
    Tendsto (fun r=>Φ r/((1-Er r)/2)) atTop (𝓝 (β:ℂ)) := by
  have a:Tendsto (fun r:ℝ=>(r:ℂ)*((1-Er r)/2)) atTop (𝓝 (1:ℂ)):=by
    have t:=e.div_const (-2:ℂ)
    rw [show (-2:ℂ)/(-2:ℂ)=1 by norm_num] at t
    exact t.congr (fun r=>by ring)
  have h:=f.div a (by norm_num:(1:ℂ)≠0)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact mul_div_mul_left _ _ (by exact_mod_cast hr.ne' : (r:ℂ)≠0)

theorem kn_actual_a_single_original_H_controls_its_physical_infinity_signed_dyonic_charges_and_the_constant_electromagnetic_potential_ratio
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (pos:0<D.sameADMMass) (s:ℝ) (sC:D.cutRadius<s) (s0:0<s):
    let m:=D.sameADMMass
    let C:=D.A.toPhysicalChart
    let e:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s
    let b:=restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s
    let Z:=((e:ℂ)-Complex.I*(b:ℂ))/(m:ℂ)
    let q:=restActualChargeNormalizingPhase Z
    let β:=Real.sqrt (Complex.normSq Z)
    let P:=(C.toActualMassUnits m pos).toActualChargePhase q (rest_mass_actual_single_phase_normalizes_signed_charge Z).1
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart∘restActualMassCoordinateDilation m
    ∃γ:ℝ,Real.cos γ=q.re ∧ Real.sin γ=q.im ∧ e=m*β*Real.cos γ ∧ b=m*β*Real.sin γ ∧
      0≤β ∧ Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut P (τ/m))) atTop (𝓝 1) ∧
      (∀r>0,D.cutRadius<m*r → restActualPhysicalOrientedFarSphericalAverage (P.twoForm true) (τ/m) P.orientation r=β ∧
        restActualPhysicalOrientedFarSphericalAverage (P.twoForm false) (τ/m) P.orientation r=0) ∧
      ∀x:ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
        let y:=fun r:ℝ=>restTimeWrittenSlice (τ/m) (x r)
        Tendsto (fun r=>P.complexPotential (y r)/originalU (P.ernst ψ) (y r)) atTop (𝓝 (β:ℂ)) := by
  intro m C e b Z q β P ψ
  obtain ⟨γ,gc,gs,_,eq,bq⟩:=kn_actual_one_original_mass_unit_charge_phase_normalizes_the_end_and_recovers_electric_AND_magnetic_flux_with_the_same_orientation m e b pos
  obtain ⟨bz,mass,charges,lim⟩:=rest_mass_actual_receipt_one_true_mass_unit_and_duality_phase H τ D pos s sC s0
  refine ⟨γ,gc,gs,eq,bq,bz,mass,charges,?_⟩
  intro x rad y
  obtain ⟨le,lf⟩:=lim x rad
  exact kn_actual_the_same_original_normalized_Ernst_and_Maxwell_monopoles_give_the_ungauged_ratio_at_infinity
    (fun r=>P.ernst ψ (y r)) (fun r=>P.complexPotential (y r)) β le lf

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_original_H_controls_its_physical_infinity_signed_dyonic_charges_and_the_constant_electromagnetic_potential_ratio
