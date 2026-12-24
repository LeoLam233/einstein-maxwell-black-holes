import TOD2_FORWARD_KN_ACTUAL_TWO_REAL_C30R_SECTIONS_WITH_THEIR_OWN_TRUE_NORMAL_MAXIMALITY_AND_CONTACT_BOUND_CONSTRUCT_ONE_FULL_UNREFLECTED_PAIRED_DIRAC_GEOMETRY_AND_ACTUAL_KILLING_DERIVATIVES_M177
import TOD2_FORWARD_KN_ACTUAL_THE_TWIST_FREE_SECOND_PROJECTIVE_POTENTIAL_OF_THE_ONE_ORIGINAL_HORIZONTAL_SECTION_IS_A_SINGLE_ORBIT_FUNCTION_READ_IN_EV_H0E44174539_M114
import TOD2_FORWARD_KN_ACTUAL_REAL_GAUSS_LAPSE_AND_POTENTIAL_SMOOTH_AT_THEIR_OWN_CENTERS_IN_THE_ORIGINAL_PHYSICAL_ATLAS_ARE_SMOOTH_ON_EVERY_WHOLE_NAT_HC347E8E56C_M113
import integration_tod3.RecoveryActualSameManifoldDevelopsFromLocalImprovedSpin

/-! The smooth radial potential and the original spin witness do not depend on
which classification branch is subsequently recognized. In the static
case log(p+N) and log N differ by the constant log 2; this does not
change the actual spin connection, source chart, or nonzero spinor. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology Manifold Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
local notation "E" => SpaceTimeModel

theorem kn_actual_adding_a_physical_constant_to_the_radial_logarithm_does_not_change_any_improved_spinor_its_chart_its_domain_or_its_positive_value
    {B:Type*} [TopologicalSpace B] (C:ActualSpatialMetricAtlas B) (u v:B→ℝ) (k:ℝ)
    (h:∀q,u q=k+v q) (vs:∀b,ContDiffOn ℝ ∞ (v∘(C.chart b).symm) (C.chart b).target)
    (q:B) (A:ActualLocalImprovedLimitAtPoint C u q) :
    ∃B':ActualLocalImprovedLimitAtPoint C v q,B'.index=A.index ∧ B'.domain=A.domain ∧ B'.spin=A.spin:=by
  let e:=C.chart A.index
  have funEq:u∘e.symm=fun z=>k+(v∘e.symm) z:=funext (fun z=>h (e.symm z))
  have row(y:SpaceModel)(hy:y∈A.domain):fderiv ℝ (u∘e.symm) y=fderiv ℝ (v∘e.symm) y:=by
    have dv:=((vs A.index).contDiffAt (e.open_target.mem_nhds (A.in_target hy))).differentiableAt (by simp)
    have hd:HasFDerivAt (fun z=>k+(v∘e.symm) z) (fderiv ℝ (v∘e.symm) y) y:=dv.hasFDerivAt.const_add k
    rw [funEq]
    exact hd.fderiv
  let B':ActualLocalImprovedLimitAtPoint C v q:={
    index:=A.index
    contains:=A.contains
    domain:=A.domain
    open_domain:=A.open_domain
    in_target:=A.in_target
    center:=A.center
    spin:=A.spin
    smooth:=A.smooth
    center_positive:=A.center_positive
    improved:=by
      intro y hy i
      have same:=A.improved y hy i
      change actualNativeSpinImprovedCov (C.metric A.index) (u∘e.symm) i A.spin y=0 at same
      simpa only [actualNativeSpinImprovedCov,normCutSpatialPartial,row y hy] using same }
  exact ⟨B',rfl,rfl,rfl⟩

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_registered_original_second_Ernst_scalar_itself_and_no_differentiated_asymptotic_datum_give_the_real_radial_potential_smooth_through_every_actual_spatial_chart_target
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (S₀ q) (K q) (Ef q) (X q) (db q) (b q)):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let po:=fun q=> -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    restActualSpatialWrittenSmooth C po:=by
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro po ec ei
  apply kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates C ec ei po
  intro q
  let e:=C.chart q
  let j:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e D.a⁻¹ z).val
  let Er:=knActualRawPhysicalMarkedErnst H D∘j
  let U:=originalU Er
  let y:=restTimeWrittenSlice 0 (e q)
  obtain ⟨P,_,_,inside,rot,safe,_,_⟩:=source q
  have us:ContDiffAt ℝ ∞ U y:=(actual_originalU_smooth_on P.dom Er rot.ernst.ernstSmooth).contDiffAt (rot.ernst.isOpen.mem_nhds inside)
  have un:U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator _ _ _ _ _ _ rot y inside (safe y inside)
  have iv:=actual_real_smooth_complex_inverse U y ∞ us un
  have vform:knActualOriginalReducedSecondPotential Er=fun z=> -(1-U z)*(U z)⁻¹:=by
    funext z
    change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul,div_eq_mul_inv]
  have vp:ContDiffAt ℝ ∞ (knActualOriginalReducedSecondPotential Er) y:=by rw [vform];exact (contDiffAt_const.sub us).neg.mul iv
  have ps:ContDiffAt ℝ ∞ (fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re) y:=(Complex.reCLM.contDiff.contDiffAt.comp y vp).neg
  have slice:ContDiff ℝ ∞ (restTimeWrittenSlice 0):=contDiff_const.add restSpatialToSpaceTime.contDiff
  have loc:=kn_actual_the_registered_second_potential_used_by_the_Dirac_book_is_the_same_original_scalar_in_every_actual_section_chart_with_its_whole_first_germ H D σ sec e
  have eq:po∘e.symm=(fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re)∘restTimeWrittenSlice 0:=loc.2.2.1
  change ContDiffAt ℝ ∞ (po∘e.symm) (e q)
  rw [eq]
  exact ps.comp (e q) slice.contDiffAt

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_adding_a_physical_constant_to_the_radial_logarithm_does_not_change_any_improved_spinor_its_chart_its_domain_or_its_positive_value
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_registered_original_second_Ernst_scalar_itself_and_no_differentiated_asymptotic_datum_give_the_real_radial_potential_smooth_through_every_actual_spatial_chart_target
