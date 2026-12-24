import TOD2_FORWARD_KN_ACTUAL_THE_UNSCALED_ADM_HARMONIC_ERNST_SCALAR_IS_THE_ORIGINAL_PHYSICAL_KILLING_SQUARE_BOTH_REAL_POTENTIALS_AND_TWIST_ON_THE_SA_H8AF3E9D353_M73
import integration_tod3.StationaryActualOriginalChartProduction
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance StationaryTransform StationaryPrimitive
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry
    (H:ClassificationInput (M:=M) (S:=S)) {p:H.outside} (W:ActualAffinePhysicalBox H p) (x:SpaceTimeModel) (hx:x∈W.dom):
    W.metric x 0 0=H.g (W.read x).val (H.T (W.read x).val) (H.T (W.read x).val):=by
  let e:=extChartAt STModel p.val
  let z:=W.coordinates x
  have hz:z∈e.target:=(W.chart_original_domain hx).1
  have back:e.symm z=(W.read x).val:=e.left_inv (W.physical x hx)
  have v:mfderiv STModel STModel e.symm z (writtenGenerator H.flow p.val z)=H.T (e.symm z):=by
    rw [writtenGenerator_eq_actual H p.val z hz]
    exact physicalTangent_chart_right_inverse p.val z hz _
  change actualCoordinatePull W.coordinates (coordTensor H.g p.val) x 0 0=_
  rw [actual_coordinatePull_chartB W.coordinates (coordTensor H.g p.val) x ((W.coordinates_smooth.contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)) 0 0,W.generator_coordinate x hx,chartB_physical]
  change H.g (e.symm z) (mfderiv STModel STModel e.symm z (writtenGenerator H.flow p.val z)) (mfderiv STModel STModel e.symm z (writtenGenerator H.flow p.val z))=_
  rw [v,back]

theorem kn_actual_the_same_original_input_produces_around_every_physical_point_one_full_rank_smooth_stationary_box_in_which_the_ADM_normalized_Ernst_scalar_is_the_true_local_Ernst_times_the_squared_clock_factor
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ) (p:H.outside):
    ∃W:ActualAffinePhysicalBox H p,
      ActualOriginalRotationChart W.dom W.metric (W.originalErnst D.electric D.magnetic D.twist) (W.originalPhi D.electric D.magnetic)
        W.originalMaxwell (W.originalCorrected D.electric D.magnetic) ∧
      ContDiffOn ℝ ∞ (fun z=>knActualRawPhysicalMarkedErnst H D (W.read z).val) W.dom ∧
      ∀z∈W.dom,knActualRawPhysicalMarkedErnst H D (W.read z).val=
        ((D.a⁻¹^2:ℝ):ℂ)*W.originalErnst D.electric D.magnetic D.twist z:=by
  obtain ⟨W₀⟩:=actual_make_affine_physical_box H p
  obtain ⟨W,orient⟩:=actual_orient_affine_physical_box W₀ D.orientation
  have orig:=W.produces_originalRotationChart D.orientation orient D.electric D.magnetic D.twist D.dElectric D.dMagnetic D.dTwist (fun y hy t=>(D.potentialsStationary y hy t).1) (fun y hy t=>(D.potentialsStationary y hy t).2) D.twistStationary
  have equality(z:SpaceTimeModel) (hz:z∈W.dom):knActualRawPhysicalMarkedErnst H D (W.read z).val=((D.a⁻¹^2:ℝ):ℂ)*W.originalErnst D.electric D.magnetic D.twist z:=by
    have norm:=kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H W z hz
    have alg(A G a b t:ℝ):((-(A^2*G)-(A*a)^2-(A*b)^2:ℝ):ℂ)+Complex.I*((A^2*t:ℝ):ℂ)=((A^2:ℝ):ℂ)*Complex.mk (-G-a^2-b^2) t:=by
      apply Complex.ext
      · change (-(A^2*G)-(A*a)^2-(A*b)^2)+(0*(A^2*t)-1*0)=A^2*(-G-a^2-b^2)-0*t
        ring
      · change 0+(0*0+1*(A^2*t))=A^2*t+0*(-G-a^2-b^2)
        ring
    let A:=D.a⁻¹
    let y: M :=(W.read z).val
    change ((-(A^2*H.g y (H.T y) (H.T y))-(A*D.electric y)^2-(A*D.magnetic y)^2:ℝ):ℂ)+Complex.I*((A^2*D.twist y:ℝ):ℂ)=((A^2:ℝ):ℂ)*Complex.mk (-W.metric z 0 0-(D.electric y)^2-(D.magnetic y)^2) (D.twist y)
    rw [norm]
    exact alg A (H.g y (H.T y) (H.T y)) (D.electric y) (D.magnetic y) (D.twist y)
  refine ⟨W,orig,?_,equality⟩
  exact (contDiffOn_const.mul orig.ernst.ernstSmooth).congr equality

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_input_produces_around_every_physical_point_one_full_rank_smooth_stationary_box_in_which_the_ADM_normalized_Ernst_scalar_is_the_true_local_Ernst_times_the_squared_clock_factor
