import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_HODGE_MARKED_ZERO_SPIN_COST_ON_THE_ORIGINAL_HORIZONTAL_SECTION_WITH_ITS_ADM_KILLING_CLOCK_AND_ACTUAL_COMPLEX_FIELDS_M88
import TOD2_FORWARD_KN_ACTUAL_THE_NATIVE_HORIZONTAL_SOURCE_IDENTIFIES_ITS_ORIGINAL_INTRINSIC_LAPSE_AND_ADM_ERNST_RADIAL_POTENTIAL_THROUGHOUT_THE_SAME_CHART_AND_ANNIHILATES_THEIR_TRUE_GAP_DIFFERENTIAL_M89
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_hodge_positive_section_chart_owns_a_genuine_box_whose_own_spin_measurements_alone_pay_a_positive_intrinsic_lapse_and_a_zero_genuine_squared_gap_differential_at_its_center
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (q:OrbitSpace H.flow H.outside) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let e:=C.chart q
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
    let o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
    let y:=actualAxisRepack.symm (0,e q)
    let f:=extChartAt STModel pt.val ∘ s
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let κ:=fun a=>(σ a).val
    let N:=knActualIntrinsicGraphLapse C κ met (fun x=>α • H.T x)
    let p:=knActualPhysicalOriginalRadialPotential H D
    ContMDiff CutModel STModel ∞ σ → ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    (∀a,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart a).symm (C.chart a).target) →
    (∀a z,C.metric a z=knActualOriginalSectionIntrinsicMetric C κ met a z) →
    0<o.sign pt.val (f y)*(actualChartJacobian f y).det →
    (∀x∈H.outside,0<1+H.g x (α • H.T x) (α • H.T x)) →
    ∃P:ActualAffinePhysicalBox H' pt,P.q=e q ∧ (∀z,(P.read z).val=s z) ∧
      (∀z∈P.dom,0<o.sign pt.val (P.coordinates z)*(actualChartJacobian P.coordinates z).det) ∧
      (knActualMarkedBoxReadsItsOwnPhysicalSpinCost H D θ P →
        0<N q ∧ HasFDerivAt ((fun a=>p a^2-N a^2)∘e.symm) (0:SpaceModel→L[ℝ]ℝ) (e q)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro e α H' reg pt o s y f met κ N p ss ec ei Mread proper gap
  obtain ⟨P,Pq,scope,pr,eqs,slots⟩:=
    kn_actual_a_genuine_given_marked_positive_orbit_chart_of_the_physical_section_keeps_all_its_coordinates_in_both_the_full_source_electrovac_equations_and_the_whole_transformed_metric H D σ sec q e (C.memSource q) θ ss ec (ei q) proper gap
  have co:P.coordinates=f:=by funext z;change extChartAt STModel pt.val (P.read z).val=extChartAt STModel pt.val (s z);rw [pr]
  have pm:0<o.sign pt.val (P.coordinates (actualAxisRepack.symm (0,P.q)))*(actualChartJacobian P.coordinates (actualAxisRepack.symm (0,P.q))).det:=by rw [co,Pq];exact proper
  have marked:=(kn_actual_one_physical_orientation_sign_at_the_center_already_fixes_every_other_point_of_the_original_stationary_box_without_relabeling_a_single_spatial_or_clock_coordinate P o).1.mp pm
  refine ⟨P,Pq,pr,marked,?_⟩
  intro cost
  let E₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let Φ:=fun z=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi (fun x=>α*D.electric x) (fun x=>α*D.magnetic x) z
  let F:=actualRecoveryNativeOriginalComplexTensor s E₀ (actualOrientedDual D.orientation H.g E₀)
  let Hc:=P.originalCorrected (fun x=>α*D.electric x) (fun x=>α*D.magnetic x)
  have wr:(fun z:E=>(P.read z).val)=s:=funext pr
  have spin:knActualZeroSpinOnTheGenuineHorizontalSlice P.dom P.metric (knActualRawPhysicalMarkedErnst H D∘s) Φ F Hc 1:=by
    change knActualZeroSpinOnTheGenuineHorizontalSlice P.dom P.metric
      (knActualRawPhysicalMarkedErnst H D∘(fun z:E=>(P.read z).val)) Φ
      (actualRecoveryNativeOriginalComplexTensor (fun z:E=>(P.read z).val) E₀ (actualOrientedDual D.orientation H.g E₀)) Hc 1 at cost
    rw [wr] at cost;exact cost
  have part:actualAxisRepack (restTimeWrittenSlice 0 (e q))=(0,e q):=by
    apply Prod.ext
    · exact (rest_time_written_slice_reads 0 (e q) (0:Ix3)).1
    · apply PiLp.ext;intro i;exact (rest_time_written_slice_reads 0 (e q) i).2
  have center:restTimeWrittenSlice 0 (e q)∈P.dom:=by
    have d:= (actual_affineTimeCell_geometry P.q P.radius P.radius_pos).2.2.1
    have dz:restTimeWrittenSlice 0 (e q)=actualAxisRepack.symm (0,P.q):=by apply actualAxisRepack.injective;rw [part,Pq,ContinuousLinearEquiv.apply_symm_apply]
    rw [dz];exact d
  have good:=kn_actual_the_two_genuine_global_orbit_scalars_coincide_throughout_every_adapted_physical_room_with_its_calculated_lapse_and_radial_potential_and_their_mass_gap_has_zero_total_differential_there H D σ sec C q P.dom P.metric Φ F Hc 1 (Or.inl rfl) ss ei Mread eqs (fun z hz=>(slots z hz).1) scope (fun z hz=>(slots z hz).2.2) spin (e q) center
  exact ⟨(e.left_inv (C.memSource q)) ▸ good.2.2.1,good.2.2.2⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_hodge_positive_section_chart_owns_a_genuine_box_whose_own_spin_measurements_alone_pay_a_positive_intrinsic_lapse_and_a_zero_genuine_squared_gap_differential_at_its_center
