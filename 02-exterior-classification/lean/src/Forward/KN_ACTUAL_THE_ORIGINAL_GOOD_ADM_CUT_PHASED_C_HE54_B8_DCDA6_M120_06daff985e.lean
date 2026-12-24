import TOD2_FORWARD_KN_ACTUAL_ONE_NATIVE_SPIN_COST_AT_THE_CENTER_OF_EACH_CHOSEN_PHYSICAL_DIRAC_ROOM_ALREADY_GIVES_THE_ZERO_QUOTIENT_DERIVATIVE_OF_ITS_HB8779363CF_M119
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_RATIO_AND_ITS_NATIVE_HODGE_SOURCE_BOX_HAVE_THE_IDENTICAL_ZERO_SECTION_DERIVATIVE_INCLUDING_THE_TRUE_ELECTRIC_MAGNETIC_CLOCK_AND_ALL_SPATIAL_MARKINGS_M91
import TOD2_FORWARD_KN_ACTUAL_THE_CONSTANT_FIRST_TRANSFORMED_POTENTIAL_ON_THE_GENUINE_DOC_EQUALS_THE_ACTUAL_TWO_SIGNED_OUTER_CHARGES_OVER_THE_UNSCALED_ADM_MASS_INCLUDING_THE_ZERO_CHARGE_CASE_M90
import TOD2_FORWARD_KN_ACTUAL_ONE_GOOD_SPACETIME_ADAPTED_REGISTRATION_PER_ORIGINAL_ORBIT_SUFFICES_FOR_A_SINGLE_AXIAL_CONSTANT_ON_THE_ENTIRE_CONNECTED_EXTERIOR_M61
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_two_zero_first_Maxwell_slots_of_the_same_global_unreflected_Dirac_geometry_force_the_entire_phased_physical_charge_to_Ernst_ratio_to_be_its_two_measured_Faraday_fluxes_over_positive_ADM_mass_at_every_original_DOC_event
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (θ:ℝ) (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)):
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let Z:=knActualOriginalChargeRatioAt H D c
    let Cfar:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (Cfar.twoForm true) τ Cfar.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (Cfar.twoForm false) τ Cfar.orientation s
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    ∀ (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
      (Ef X db:OrbitSpace H.flow H.outside→V3) (β:OrbitSpace H.flow H.outside→ℝ),
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K q) (Ef q) (X q) (db q) (β q)) →
    (∀q,(slots q).E₁=0 ∧ (slots q).B₁=0) →
    (∀x∈H.outside,Z x=c*Q) ∧
     (c=restActualChargeNormalizingPhase Q→∀x∈H.outside,Z x=(Real.sqrt (Complex.normSq Q):ℂ)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro c Z EC Qe Qm Q slots K E₀ X db β marked zero
  let O:=fun q=>Z (D.product (0,q)).val
  let _:SimplyConnectedSpace H.outside:=H.actualOutside_simplyConnected
  let _:PreconnectedSpace H.actualOutsideOpen:=(show PreconnectedSpace H.outside from inferInstance)
  let π:H.actualOutsideOpen→OrbitSpace H.flow H.outside:=fun p=>(D.product.symm p).2
  have cp:Continuous π:=continuous_snd.comp D.productInverseSmooth.continuous
  have sur:Surjective π:=fun q=>⟨D.product (0,q),congrArg Prod.snd (D.product.symm_apply_apply (0,q))⟩
  have pre:IsPreconnected (univ:Set (OrbitSpace H.flow H.outside)):=by
    have v:= (isPreconnected_univ (α:=H.actualOutsideOpen)).image π cp.continuousOn
    rwa [image_univ,sur.range_eq] at v
  have der(q:OrbitSpace H.flow H.outside):HasFDerivAt (O∘(C.chart q).symm) (0:SpaceModel→L[ℝ]ℂ) (C.chart q q):=
    kn_actual_the_two_zero_first_field_slots_of_the_one_global_Dirac_booking_at_an_arbitrary_original_orbit_already_make_the_original_marked_charge_ratio_derivative_zero_in_its_own_center_chart_without_any_other_source_measurement H D θ σ sec C q (slots q) (K q) (E₀ q) (X q) (db q) (β q) (marked q) (zero q).1 (zero q).2
  have part(L:ℂ→L[ℝ]ℝ) (a b:OrbitSpace H.flow H.outside):L (O a)=L (O b):=by
    have each(q:OrbitSpace H.flow H.outside):HasFDerivAt ((fun i=>L (O i))∘(C.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) (C.chart q q):=by
      have h:=L.hasFDerivAt.comp (C.chart q q) (der q)
      rw [ContinuousLinearMap.comp_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall (fun _=>rfl))
    exact kn_actual_one_zero_differential_in_any_single_physical_chart_per_original_point_gives_one_constant_on_the_entire_connected_open_side C univ isOpen_univ pre (fun i=>L (O i))
      (fun q _=>⟨q,C.memSource q,each q⟩) a (mem_univ _) b (mem_univ _)
  have same(a b:OrbitSpace H.flow H.outside):O a=O b:=Complex.ext (part Complex.reCLM a b) (part Complex.imCLM a b)
  let R:=max H.R 0+1
  have rp:0<R:=(le_max_right H.R 0).trans_lt (lt_add_one _)
  let v:=R • endUnitAxis 0
  have rv:‖v‖=R:=by simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos rp,actual_recovery_end_axis_norm,mul_one]
  let q₀:=H.actualTailQuotient (⟨v,rv.symm ▸ ((le_max_left H.R 0).trans_lt (lt_add_one _))⟩:H.FarLabel)
  have fixed(x:M) (hx:x∈H.outside):Z x=O q₀:=by
    let z:H.actualOutsideOpen:=⟨x,hx⟩
    have id:=kn_actual_the_same_phased_original_charge_ratio_at_any_event_is_its_zero_clock_value_over_the_actual_orbit H D c z
    exact id.symm.trans (same _ _)
  have v:=kn_actual_any_constant_value_of_the_same_original_phase_normalized_charge_ratio_is_the_ordered_pair_of_its_two_genuine_signed_far_fluxes_divided_by_its_actual_unscaled_ADM_mass H τ D mp s sc sp c (O q₀) fixed
  exact ⟨fun x hx=>(fixed x hx).trans v.1,fun align x hx=>(fixed x hx).trans (v.2 align)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_zero_first_Maxwell_slots_of_the_same_global_unreflected_Dirac_geometry_force_the_entire_phased_physical_charge_to_Ernst_ratio_to_be_its_two_measured_Faraday_fluxes_over_positive_ADM_mass_at_every_original_DOC_event
