import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_ORIGINAL_DUALITY_ROTATED_FIELD_AND_RAW_ERNST_GAUSS_WINDOWS_ON_THE_UNSCALED_ROUND_SHELL_FORCE_ZERO_RADIAL_DRIFT_WITHOUT_A_GRADIENT_OR_REGULARITY_HYPOTHESIS_M80
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_STATIONARY_METRIC_AND_ERNST_POTENTIAL_TRANSPORT_THE_SAME_GENUINE_GRADIENT_AND_ITS_SIGNED_NORM_FROM_ONE_SECTION_TO_EVERY_PHYSICAL_TIME_M78
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4 RestHarmonic SpinEnd SpinClifford StationaryRicci ChartCovariance StationaryTransform StationaryRotation StationaryPrimitive PairedGeometry SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


theorem kn_actual_the_true_original_non_MP_Gauss_book_at_one_physical_event_computes_the_dual_and_signed_squared_length_of_its_own_radial_Ernst_differential
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (N:OrbitSpace H.flow H.outside→ℝ) (np:∀q,0<N q) (pp:∀q,0<knActualPhysicalOriginalRadialPotential H D q)
    (k θ:ℝ) (p:H.actualOutsideOpen) (node:knActualTrueRoundNativeGaussAtPhysicalEvent H D N k θ p):
    let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    ∃w:TVec p.val,(∀l,mfderiv STModel RModel P p.val l=H.g p.val w l) ∧
      ∃δ>0,H.g p.val w w=δ*((N (H.actualOrbitProjection p)/D.sameADMMass)^2-k^2):=by
  intro P
  obtain ⟨K,Ω,Φ,Cor,s,hp,hy,fd,idiff,R,safe,sg,cost,pos,nr,kr,wr⟩:=node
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

theorem kn_actual_the_true_global_section_alone_pays_the_non_MP_radial_drift_on_the_entire_original_DOC_from_its_one_family_of_Maxwell_Gauss_measurements
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<D.sameADMMass)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (Y:OrbitSpace H.flow H.outside→SpaceModel) (c:SpaceModel) (d k θ:ℝ) (dn:0≤d)
    (e:(OrbitSpace H.flow H.outside)≃ₜactualRecoveryRadialExterior c (D.sameADMMass*d)) (read:∀q,(e q).val=Y q)
    (N:OrbitSpace H.flow H.outside→ℝ) (np:∀q,0<N q) (pp:∀q,0<knActualPhysicalOriginalRadialPotential H D q)
    (sq:∀q,(knActualPhysicalOriginalRadialPotential H D q)^2-(N q)^2=d^2)
    (rad:∀q,dist (Y q) c=D.sameADMMass*(knActualPhysicalOriginalRadialPotential H D q+N q))
    (node:∀q,knActualTrueRoundNativeGaussAtPhysicalEvent H D N k θ (σ q)):k=0:=by
  let P:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
  have reg:ContMDiffOn STModel RModel ∞ P H.outside:=kn_actual_the_true_ADM_radial_Ernst_potential_is_smooth_on_the_real_DOC_from_its_own_positive_orbit_values_without_any_spacetime_regularity_input H D pp
  have deriv(z:M) (hz:z∈H.outside):MDifferentiableAt STModel RModel P z:=(reg.contMDiffAt (H.actualOutside_isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have cont:=kn_actual_the_single_original_time_orientation_applied_to_the_differential_of_a_C_one_scalar_is_continuous_on_its_entire_original_open_domain H H.outside H.actualOutside_isOpen P (reg.of_le (by simp))
  apply kn_actual_the_original_DOC_forces_its_native_round_Cartan_constant_to_vanish_before_identifying_the_Kerr_Newman_model_without_any_horizon_axis_or_angular_zero H D mp Y c d k dn e read N np pp sq rad deriv cont
  apply kn_actual_the_single_true_stationary_section_controls_the_genuine_radial_gradient_and_its_signed_length_on_the_entire_original_DOC H D σ sec (fun q=>(N q/D.sameADMMass)^2-k^2) deriv
  intro q
  have m:=kn_actual_the_true_original_non_MP_Gauss_book_at_one_physical_event_computes_the_dual_and_signed_squared_length_of_its_own_radial_Ernst_differential H D N np pp k θ (σ q) (node q)
  simpa only [sec q] using m

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_original_non_MP_Gauss_book_at_one_physical_event_computes_the_dual_and_signed_squared_length_of_its_own_radial_Ernst_differential
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_global_section_alone_pays_the_non_MP_radial_drift_on_the_entire_original_DOC_from_its_one_family_of_Maxwell_Gauss_measurements
