import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_POSITIVE_CONE_GRAM_AND_ITS_OWN_RAW_LOGARITHMIC_ORBIT_PRODUCT_GIVE_THE_WHOLE_SMOOTH_FOUR_DIMENSIONAL_KN_CHART_IN_ORIGINAL_MASS_UNITS_M73
import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_SOURCE_DUALITY_ANGLE_BOTH_MAKES_PHI_OVER_U_REAL_AND_RETURNS_THE_TWO_TRUE_SIGNED_ORIGINAL_FLUXES_IN_THE_PUBLISHED_PARAMETERS_M38
/-! The already produced smooth *physical* shell chart supplies its own full-rank jets (its coordinate expression in itself is the identity). Grounding its radial factor in the measured old ADM mass and the signed Hodge fluxes produces one actual four-dimensional chart, with the original generator, both signed charges and the parameter of the horizon, including the extreme and zero-charge cases. -/
namespace EMClassification.Tod3.Recovery
open Set Metric Filter Function Tod4 PairedGeometry SpinClifford RestHarmonic KNConverse ConverseGlue
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_single_developed_physical_shell_after_its_mass_is_identified_with_the_measured_original_ADM_mass_produces_the_actual_four_dimensional_exterior_chart_both_signed_charges_the_horizon_gap_and_its_one_stationary_generator
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p₀:NNReal) (p1:p₀<1) (lip:LipschitzWith p₀ (normOriginalRestHarmonicSpatialDisplacement D.u))
    (mp:0<D.sameADMMass) (s Qe Qm θ d speed:ℝ) (ve:0≤speed) (dn:0≤d)
    (el:Qe=restActualPhysicalOrientedFarSphericalAverage (D.A.toPhysicalChart.twoForm true) τ D.A.toPhysicalChart.orientation s)
    (ma:Qm=restActualPhysicalOrientedFarSphericalAverage (D.A.toPhysicalChart.twoForm false) τ D.A.toPhysicalChart.orientation s)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (es:e.source=univ)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (P:OrbitSpace H.flow H.outside≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let M₀:=D.sameADMMass
    let z:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(M₀:ℂ)
    let β:=Real.sqrt (Complex.normSq z)
    let a:=M₀*speed
    let κ:=actualRoundLapseScale d
    let Z:=fun q=>(M₀*κ)⁻¹ • (e q-c)
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase z →
    M₀^2*speed^2=1-β^2-d^2 →
    (∀q,(P q).2.val=Real.exp (-(P q).1.val) • Z q) →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ContMDiff CutModel STModel ∞ σ →
    ∃(unit:d^2+a^2+β^2=1),
      let k:=knActualRoundParameters M₀ a β d mp (mul_nonneg mp.le ve) unit
      let f:=knActualDevelopedLabelsToPhysicalCartesian M₀ κ d 0 R
      k.mass=M₀ ∧ k.spin=M₀^2*speed ∧ k.angularMomentum=M₀^3*speed ∧
      k.outerRadius=M₀+M₀*d ∧ (k.degenerate↔d=0) ∧
      k.electric*Real.cos θ=restActualPhysicalOrientedFarSphericalAverage (D.A.toPhysicalChart.twoForm true) τ D.A.toPhysicalChart.orientation s ∧
      k.electric*Real.sin θ=restActualPhysicalOrientedFarSphericalAverage (D.A.toPhysicalChart.twoForm false) τ D.A.toPhysicalChart.orientation s ∧
      NormalizesAtEnd H D.a⁻¹ ∧ ∃C:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen k.toPhysicalConverse:Set E),
        (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (f (Z q))) ∧
        (∀x∈H.outside,mfderiv STModel STModel C.toFun x (D.a⁻¹ • H.T x)=eAxis 0) ∧
        ∀x∈H.outside,∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro m z β a κ Z phase bal angular ef ei ss
  have unit:d^2+a^2+β^2=1:=by
    change d^2+(m*speed)^2+β^2=1
    rw [mul_pow];linarith only [bal]
  refine ⟨unit,?_⟩
  intro k f
  have rank(q:OrbitSpace H.flow H.outside):
      ∃w:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,q∈w.source ∧
        ContMDiffAt CutModel NativeSpaceModel ∞ w q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w q) ∧
        ContDiffAt ℝ ∞ (e∘w.symm) (w q) ∧ IsUnit (actualNativeSpatialJacobian (e∘w.symm) (w q)).det:=by
    have hq:q∈e.source:=es.symm ▸ mem_univ q
    have hz:=e.map_source hq
    have germ:(e∘e.symm)=ᶠ[𝓝 (e q)] id:=(e.open_target.eventually_mem hz).mono fun _ hy=>e.right_inv hy
    refine ⟨e,hq,(ef q hq).contMDiffAt (e.open_source.mem_nhds hq),(ei _ hz).contMDiffAt (e.open_target.mem_nhds hz),contDiffAt_id.congr_of_eventuallyEq germ,?_⟩
    rw [actualNativeSpatialJacobian,germ.fderiv_eq,fderiv_id,actual_spatial_transfer_det]
    change IsUnit (LinearMap.det (LinearMap.id:SpaceModel→ₗ[ℝ]SpaceModel))
    rw [LinearMap.det_id]
    exact isUnit_one
  have good:0<m*κ:=mul_pos mp (actual_round_lapse_scale_positive d)
  have normed:=(kn_actual_the_true_native_developing_full_rank_jets_give_the_required_local_homeomorphism_and_the_same_regular_normalized_jets_after_one_raw_mass_dilation e c (m*κ)⁻¹ (inv_ne_zero good.ne') rank).2
  obtain ⟨time,C,flow,gen,trans⟩:=kn_actual_original_round_development_and_ADM_units_supply_the_entire_true_cartesian_chart_clock_and_Killing_generator H τ D p₀ p1 lip mp a β d (mul_nonneg mp.le ve) dn unit Z 0 R P (fun q=>by simpa only [sub_zero] using angular q) σ sect normed ss
  obtain ⟨γ,hc,hs,_,qr,qm⟩:=kn_actual_one_original_mass_unit_charge_phase_normalizes_the_end_and_recovers_electric_AND_magnetic_flux_with_the_same_orientation m Qe Qm mp
  have cs:Real.cos θ=Real.cos γ:=(congrArg Complex.re phase).trans hc.symm
  have sn:Real.sin θ=Real.sin γ:=(congrArg Complex.im phase).trans hs.symm
  have par:=kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin m a β d mp (mul_nonneg mp.le ve) dn unit
  refine ⟨rfl,?_,?_,par.1,par.2.2.1,?_,?_,time,C,flow,gen,trans⟩
  · change m*(m*speed)=m^2*speed
    ring
  · rw [par.2.1]
    change m^2*(m*speed)=m^3*speed
    ring
  · change m*β*Real.cos θ=_
    rw [cs];exact qr.symm.trans el
  · change m*β*Real.sin θ=_
    rw [sn];exact qm.symm.trans ma

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_developed_physical_shell_after_its_mass_is_identified_with_the_measured_original_ADM_mass_produces_the_actual_four_dimensional_exterior_chart_both_signed_charges_the_horizon_gap_and_its_one_stationary_generator
