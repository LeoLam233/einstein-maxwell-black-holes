import TOD2_FORWARD_KN_ACTUAL_THE_RAW_INPUT_MAKES_ITS_OWN_ADM_ERNST_SMOOTH_EVERYWHERE_AND_ITS_TRUE_RADIAL_POTENTIAL_SMOOTH_WHEREVER_THE_ACTUAL_PHYSICAL_RADIAL_VALUE_IS_POSITIVE_M79
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_TIME_ORIENTATION_PAIRS_CONTINUOUSLY_WITH_THE_REAL_RADIAL_COVECTOR_FROM_ITS_GENUINE_C_ONE_POTENTIAL_WITHOUT_ANOTHER_OBSERVER_OR_VELOCITY_BOUND_M77
import TOD2_FORWARD_KN_ACTUAL_NATIVE_ELECTROMAGNETIC_GAUSS_READS_IN_A_GENUINE_OLD_CHART_CONSTRUCT_THE_ACTUAL_SPACETIME_GRADIENT_OF_THE_ORIGINAL_RADIAL_SCALAR_AND_ITS_SIGNED_LENGTH_M76
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_DOC_ALONE_FORCES_THE_CONSTANT_AXIAL_READ_TO_VANISH_ON_THE_GENUINE_ROUND_MASS_SHELL_WITHOUT_ANY_AXIS_POLE_OR_A_PRESELECTED_INTERIOR_MODEL_M78
import integration_tod3.RecoveryActualVanishingTrueSpinCostInThePhysicalNativeRotatedChartForcesTheOriginalForwardSection
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 RestHarmonic SpinEnd SpinClifford StationaryRicci ChartCovariance StationaryTransform StationaryRotation StationaryPrimitive PairedGeometry SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualTrueRoundNativeGaussAtPhysicalEvent
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (N:OrbitSpace H.flow H.outside→ℝ) (k θ:ℝ) (p:H.actualOutsideOpen):Prop:=
  ∃(K:OpenPartialHomeomorph E M) (Ω:Set E) (Φ:E→ℂ) (Cor:E→Two) (s:ℝ),
    let y:=K.symm p.val
    let old:=restMassActualNativeSpacetimeTensorPull K H.g
    let Er:=knActualRawPhysicalMarkedErnst H D ∘ K
    let Maxwell:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    let F:=actualRecoveryNativeOriginalComplexTensor K Maxwell (actualOrientedDual D.orientation H.g Maxwell)
    let U:=originalU Er
    let δ:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric old δ
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric old U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F Cor W (Real.pi/2)
    let B:=registeredAngleSecond U Cor W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U Cor
    let V₂:=knActualOriginalReducedSecondPotential Er
    let n:=restMassTrueGraphLapse G
    let u:=fun z=>Real.log (-(V₂ z).re+n z)
    let h:=restMassPhysicalSpatialBlock G y
    let X:=(actualRecoveryTrueProductShift G y).ofLp
    let v:=fun i:Ix3=>chartPartial u y i.succ
    p.val∈K.target ∧ y∈Ω ∧ MDifferentiableAt STModel STModel K y ∧ MDifferentiableAt STModel STModel K.symm p.val ∧
    ActualOriginalRotationChart Ω old Er Φ F Cor ∧ (∀z∈Ω,0<1+old z 0 0) ∧ (s=1∨s= -1) ∧
    (∀z∈Ω,knActualFullyMeasuredPhysicalGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (fun t=>Φ t/U t) V₂ z) ∧
    (∀l:Tangent,l≠0→0<spinPhysicalQuadratic h l) ∧
    n y=N (H.actualOrbitProjection p) ∧ (∑i:Ix3,v i*X i)=k ∧ (∑i:Ix3,∑j:Ix3,h⁻¹ i j*(v i*v j))=D.sameADMMass⁻¹^2

theorem kn_actual_from_the_same_true_round_mass_shell_and_its_registered_original_Maxwell_Gauss_data_the_raw_DOC_forces_radial_drift_zero_without_an_independent_gradient_regularity_or_axis_hypothesis
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<D.sameADMMass)
    (Y:OrbitSpace H.flow H.outside→SpaceModel) (c:SpaceModel) (d k θ:ℝ) (dn:0≤d)
    (e:(OrbitSpace H.flow H.outside)≃ₜactualRecoveryRadialExterior c (D.sameADMMass*d)) (read:∀q,(e q).val=Y q)
    (N:OrbitSpace H.flow H.outside→ℝ) (np:∀q,0<N q) (pp:∀q,0<knActualPhysicalOriginalRadialPotential H D q)
    (sq:∀q,(knActualPhysicalOriginalRadialPotential H D q)^2-(N q)^2=d^2)
    (rad:∀q,dist (Y q) c=D.sameADMMass*(knActualPhysicalOriginalRadialPotential H D q+N q))
    (node:∀p:H.actualOutsideOpen,knActualTrueRoundNativeGaussAtPhysicalEvent H D N k θ p):k=0:=by
  let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
  have reg:ContMDiffOn STModel RModel ∞ P H.outside:=kn_actual_the_true_ADM_radial_Ernst_potential_is_smooth_on_the_real_DOC_from_its_own_positive_orbit_values_without_any_spacetime_regularity_input H D pp
  have C:=kn_actual_the_single_original_time_orientation_applied_to_the_differential_of_a_C_one_scalar_is_continuous_on_its_entire_original_open_domain H H.outside H.actualOutside_isOpen P (reg.of_le (by simp))
  apply kn_actual_the_original_DOC_forces_its_native_round_Cartan_constant_to_vanish_before_identifying_the_Kerr_Newman_model_without_any_horizon_axis_or_angular_zero H D mp Y c d k dn e read N np pp sq rad (fun z hz=>(reg.contMDiffAt (H.actualOutside_isOpen.mem_nhds hz)).mdifferentiableAt (by simp)) C
  intro p
  obtain ⟨K,Ω,Φ,Cor,s,hp,hy,fd,idiff,R,safe,sg,cost,pos,nr,kr,wr⟩:=node p
  let y:=K.symm p.val
  let old:=restMassActualNativeSpacetimeTensorPull K H.g
  let Er:=knActualRawPhysicalMarkedErnst H D∘K
  let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let F:=actualRecoveryNativeOriginalComplexTensor K F₀ (actualOrientedDual D.orientation H.g F₀)
  let U:=originalU Er
  let G:=registeredAngleMetric old U (fun _=>actualRecoveryNativeGaugeFromOldMetric old (registeredAngleD U (Real.pi/2))) (Real.pi/2)
  let v:=fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re
  have back:K y=p.val:=K.right_inv hp
  have pd:MDifferentiableAt STModel STModel K.symm (K y):=by rw [back];exact idiff
  have val:v y=knActualPhysicalOriginalRadialPotential H D (H.actualOrbitProjection p):=by
    change P (K y)=_
    rw [back]
    exact (kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D p).symm
  have nz:v y+restMassTrueGraphLapse G y≠0:=(add_pos (val.symm ▸ pp _) (nr.symm ▸ np _)).ne'
  obtain ⟨_,del,w,lr,norm⟩:=kn_actual_the_registered_original_Gauss_chart_and_its_genuine_metric_and_radial_potential_construct_an_actual_physical_gradient_with_the_computed_signed_square_on_the_original_tangent_space H.g P K Ω old Er Φ F Cor R safe s sg y hy (K.map_target hp) fd pd cost pos nz (Eventually.of_forall (fun _=>rfl)) (fun _ _=>rfl)
  apply Eq.mp (congrArg (fun z:M=>∃v:TVec z,(∀l,mfderiv STModel RModel P z l=H.g z v l) ∧ ∃D₀>0,H.g z v v=D₀*((N (H.actualOrbitProjection p)/D.sameADMMass)^2-k^2)) back)
  refine ⟨w,lr,_,del,?_⟩
  rw [norm,kr,wr,nr]
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_from_the_same_true_round_mass_shell_and_its_registered_original_Maxwell_Gauss_data_the_raw_DOC_forces_radial_drift_zero_without_an_independent_gradient_regularity_or_axis_hypothesis
