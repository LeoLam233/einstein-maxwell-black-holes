import TOD2_FORWARD_KN_ACTUAL_THE_LITERAL_FIRST_ROTATED_POTENTIAL_HAS_ZERO_FOUR_DIMENSIONAL_DERIVATIVE_AND_VANISHING_FIRST_COMPLEX_FIELD_THROUGHOUT_EACH_TRUE_BOX_FROM_ITS_OWN_SECTION_SPIN_COST_M90
import TOD2_FORWARD_KN_ACTUAL_THE_PHASED_COMPLEX_POTENTIAL_AND_ITS_RATIO_ON_THE_TRUE_ORIGINAL_SECTION_ARE_INDEPENDENT_OF_THE_KILLING_CLOCK_AND_ARE_READ_BY_THE_SAME_REAL_ADM_HARMONIC_TAIL_FIELDS_M89
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_of_the_same_true_boxes_on_the_physical_orbit_supplies_a_zero_derivative_of_the_original_two_charge_ratio_on_its_own_native_section_without_an_extra_germ_registration
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (θ:ℝ) (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (q:OrbitSpace H.flow H.outside) (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    let Z:=knActualOriginalChargeRatioAt H D c
    let O:=fun b=>Z (D.product (0,b)).val
    let W:=actualRecoveryNativeSectionAdaptedProduct H D σ
    ∀P:ActualAffinePhysicalBox H' pt,P.q=e q →
      (∀z,(P.read z).val=(restMassActualProductChartRead W e α z).val) →
      (∀z∈P.dom,0<o.sign pt.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det) →
      (∀x∈H.outside,0<1+H.g x (α • H.T x) (α • H.T x)) →
      knActualMarkedBoxReadsItsOwnPhysicalSpinCost H D θ P →
      HasFDerivAt (O ∘ e.symm) (0:SpaceModel→L[ℝ]ℂ) (e q):=by
  intro α H' reg pt o c Z O W P addr read proper gap cost
  let s:=fun z:E=>(P.read z).val
  let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
  let Φ:=fun z=>c*P.originalPhi (fun x=>α*D.electric x) (fun x=>α*D.magnetic x) z
  let U:=originalU Er
  let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let F:=actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀)
  let K:=P.originalCorrected (fun x=>α*D.electric x) (fun x=>α*D.magnetic x)
  let y:=restTimeWrittenSlice 0 (e q)
  have part:actualAxisRepack y=(0,e q):=by
    apply Prod.ext
    · exact (rest_time_written_slice_reads 0 (e q) (0:Ix3)).1
    · apply PiLp.ext;intro i;exact (rest_time_written_slice_reads 0 (e q) i).2
  have center:y∈P.dom:=by
    have dz:y=actualAxisRepack.symm (0,P.q):=by apply actualAxisRepack.injective;rw [part,addr,ContinuousLinearEquiv.apply_symm_apply]
    rw [dz]
    exact (actual_affineTimeCell_geometry P.q P.radius P.radius_pos).2.2.1
  obtain ⟨_,rot⟩:=kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ pt P proper
  have safe(z:E) (hz:z∈P.dom):0<1+P.metric z 0 0:=by
    rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P z hz]
    exact gap (s z) (reg ▸ (P.read z).property)
  have full:=(kn_actual_one_source_spin_measurement_on_the_true_horizontal_section_forces_the_entire_complex_first_transformed_field_and_the_full_original_charge_to_Ernst_ratio_differential_to_vanish_on_its_whole_four_dimensional_room P.dom P.metric Er Φ F K rot safe 1 (Or.inl rfl) cost y center).2.2
  have proj(b:OrbitSpace H.flow H.outside):(D.product.symm (σ b)).2=b:=by
    have h:=D.orbit (D.product.symm (σ b)).1 (D.product.symm (σ b)).2
    rw [Prod.mk.eta,D.product.apply_symm_apply,sec] at h;exact h.symm
  have secRead(x:SpaceModel):s (restTimeWrittenSlice 0 x)=(σ (e.symm x)).val:=by
    let b:=e.symm x
    have old:D.product ((D.product.symm (σ b)).1,b)=σ b:=by
      calc
        _=D.product ((D.product.symm (σ b)).1,(D.product.symm (σ b)).2):=congrArg (fun u=>D.product ((D.product.symm (σ b)).1,u)) (proj b).symm
        _=σ b:=by rw [Prod.mk.eta,D.product.apply_symm_apply]
    change (P.read (restTimeWrittenSlice 0 x)).val=_
    rw [read]
    exact congrArg Subtype.val ((rest_mass_actual_graph_global_product_true_thin_section D.product (fun a=>(D.product.symm (σ a)).1) e α x).trans old)
  have xy:(O∘e.symm)=(fun v=>Φ v/U v)∘restTimeWrittenSlice 0:=by
    funext x
    have h:=kn_actual_the_same_phased_original_charge_ratio_at_any_event_is_its_zero_clock_value_over_the_actual_orbit H D c (σ (e.symm x))
    rw [sec] at h
    change O (e.symm x)=Z (s (restTimeWrittenSlice 0 x))
    rw [secRead];exact h
  rw [xy]
  simpa only [ContinuousLinearMap.zero_comp] using full.comp (e q) (rest_time_written_slice_hasFDerivAt 0 (e q))

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_of_the_same_true_boxes_on_the_physical_orbit_supplies_a_zero_derivative_of_the_original_two_charge_ratio_on_its_own_native_section_without_an_extra_germ_registration
