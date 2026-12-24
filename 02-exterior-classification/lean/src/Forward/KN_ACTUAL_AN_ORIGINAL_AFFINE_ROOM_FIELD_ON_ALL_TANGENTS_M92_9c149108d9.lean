import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_HODGE_MARKED_ZERO_SPIN_COST_ON_THE_ORIGINAL_HORIZONTAL_SECTION_WITH_ITS_ADM_KILLING_CLOCK_AND_ACTUAL_COMPLEX_FIELDS_M88
import integration_tod3.RestActualGeodesicCoordinateGamma
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_original_spacetime_affine_read_has_surjective_true_manifold_derivative_at_every_point_of_its_actual_room
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (P:ActualAffinePhysicalBox H p) (y:E) (hy:y∈P.dom):
    let s:=fun z:E=>(P.read z).val
    Surjective (mfderiv NativeSpaceTimeModel STModel s y):=by
  intro s
  let e:=extChartAt STModel p.val
  let f:=P.coordinates
  let L:=mfderiv NativeSpaceTimeModel STModel s y
  let J:=actualChartJacobian f y
  have sm:ContMDiffOn NativeSpaceTimeModel STModel ∞ s P.dom:=(contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn P.smooth
  have ds:MDifferentiableAt NativeSpaceTimeModel STModel s y:=(sm.contMDiffAt (P.dom_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have de:MDifferentiableAt STModel NativeSpaceTimeModel e (s y):=by
    have cs:ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source:=by simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞ (extChartAt STModel p.val) (chartAt E p.val).source)
    exact (cs.contMDiffAt ((isOpen_extChartAt_source p.val).mem_nhds (P.physical y hy))).mdifferentiableAt (by simp)
  have df:DifferentiableAt ℝ f y:=(P.coordinates_smooth.contDiffAt (P.dom_open.mem_nhds hy)).differentiableAt (by simp)
  have chain:fderiv ℝ f y=(mfderiv STModel NativeSpaceTimeModel e (s y)).comp L:=by
    change fderiv ℝ (e∘s) y=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp y de ds]
  have coordinate(v:E):J *ᵥ v.ofLp=(fderiv ℝ f y v).ofLp:=rest_mass_actual_written_jacobian_mulvec_is_fderiv f y df v
  have two:J⁻¹*J=1:=Matrix.nonsing_inv_mul _ (P.unit y hy)
  have inj:Injective L.toLinearMap:=by
    intro v w eq
    have a:fderiv ℝ f y v=fderiv ℝ f y w:=by rw [chain];exact congrArg (mfderiv STModel NativeSpaceTimeModel e (s y)) eq
    have tr:=congrArg (fun b:Ix4→ℝ=>J⁻¹ *ᵥ b) ((coordinate v).trans ((congrArg (fun x:E=>x.ofLp) a).trans (coordinate w).symm))
    simp only [Matrix.mulVec_mulVec,two,Matrix.one_mulVec] at tr
    exact PiLp.ext (fun i=>congrFun tr i)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp inj

theorem kn_actual_one_original_spacetime_affine_box_measurement_of_all_zero_components_of_any_genuine_tensor_is_vanishing_on_the_entire_original_tangent_fiber_with_no_rank_registration
    {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside} (P:ActualAffinePhysicalBox H p) (B:MetricField M) (y:E) (hy:y∈P.dom)
    (zero:P.pullOriginal B y=0):B (P.read y).val=0:=by
  let s:=fun z:E=>(P.read z).val
  let L:=mfderiv NativeSpaceTimeModel STModel s y
  have sur:Surjective L:=kn_actual_every_original_spacetime_affine_read_has_surjective_true_manifold_derivative_at_every_point_of_its_actual_room P y hy
  have native:restMassActualNativeSpacetimeTensorPull s B y=0:=(kn_actual_a_true_affine_stationary_chart_reads_an_arbitrary_physical_tensor_on_its_own_four_manifold_derivative_columns P B y hy).symm.trans zero
  apply ContinuousLinearMap.ext;intro v
  apply ContinuousLinearMap.ext;intro w
  obtain ⟨a,rfl⟩:=sur v
  obtain ⟨b,rfl⟩:=sur w
  have h:=actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings B s y a b
  change chartB (restMassActualNativeSpacetimeTensorPull s B) y a b=B (s y) (L a) (L b) at h
  change B (s y) (L a) (L b)=0
  have empty (u v:E):chartB (restMassActualNativeSpacetimeTensorPull s B) y u v=0:=by
    rw [chartB_eval,native];simp
  exact h.symm.trans (empty a b)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_original_spacetime_affine_box_measurement_of_all_zero_components_of_any_genuine_tensor_is_vanishing_on_the_entire_original_tangent_fiber_with_no_rank_registration
