import integration_tod3.RestActualGeodesicCoordinateGamma
import integration_tod3.StationaryActualOriginalChartProduction
import integration_tod3.RestActualOriginalTailActualInverseGerm
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_physical_stationary_box_has_a_true_smooth_local_inverse_at_each_point_from_its_full_rank_four_jets
    (f:E→E) (z:E) (c:ContDiffAt ℝ ∞ f z) (unit:IsUnit (actualChartJacobian f z).det):
    ∃K:OpenPartialHomeomorph E E,z∈K.source ∧ f z∈K.target ∧ (∀y,K y=f y) ∧ ContDiffAt ℝ ∞ K.symm (f z):=by
  let J:=actualChartJacobian f z
  let L:=fderiv ℝ f z
  have r(v:E):J *ᵥ v.ofLp=(L v).ofLp:=rest_mass_actual_written_jacobian_mulvec_is_fderiv f z (c.differentiableAt (by simp)) v
  have inj:Injective L.toLinearMap:=by
    intro v w eq
    have tr:=congrArg (fun b:Ix4→ℝ=>J⁻¹ *ᵥ b) ((r v).trans ((congrArg (fun x:E=>x.ofLp) eq).trans (r w).symm))
    have ji:J⁻¹*J=1:=Matrix.nonsing_inv_mul _ unit
    simp only [Matrix.mulVec_mulVec,ji,Matrix.one_mulVec] at tr
    exact PiLp.ext (fun i=>congrFun tr i)
  let J₀: E≃L[ℝ]E:=(LinearEquiv.ofBijective L.toLinearMap ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp inj⟩).toContinuousLinearEquiv
  have d:HasFDerivAt f J₀.toContinuousLinearMap z:=(c.differentiableAt (by simp)).hasFDerivAt
  let K:=c.toOpenPartialHomeomorph f d (by simp)
  exact ⟨K,c.mem_toOpenPartialHomeomorph_source d (by simp),c.image_mem_toOpenPartialHomeomorph_target d (by simp),fun _=>rfl,c.to_localInverse d (by simp)⟩

theorem kn_actual_smoothness_of_a_scalar_in_one_actual_full_rank_stationary_box_is_smoothness_of_that_same_original_spacetime_scalar_at_the_marked_event
    {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H:ClassificationInput (M:=M) (S:=S)) (p:H.outside) (W:ActualAffinePhysicalBox H p)
    (P:M→F) (reg:ContDiffOn ℝ ∞ (fun z=>P (W.read z).val) W.dom):
    ContMDiffAt STModel 𝓘(ℝ,F) ∞ P p.val:=by
  let z:=actualAxisRepack.symm (0,W.q)
  let e:=extChartAt STModel p.val
  have zd:z∈W.dom:=(actual_affineTimeCell_geometry W.q W.radius W.radius_pos).2.2.1
  have cen:(W.read z).val=p.val:=congrArg Subtype.val W.center
  have ev:W.coordinates z=e p.val:=congrArg e cen
  obtain ⟨K,src,target,read,smooth⟩:=kn_actual_the_original_physical_stationary_box_has_a_true_smooth_local_inverse_at_each_point_from_its_full_rank_four_jets W.coordinates z (W.coordinates_smooth.contDiffAt (W.dom_open.mem_nhds zd)) (W.unit z zd)
  rw [ev] at target smooth
  have back:K.symm (e p.val)=z:=by rw [←ev,←read z];exact K.left_inv src
  have ec:ContMDiffAt STModel STModel ∞ e p.val:=contMDiffAt_extChartAt
  have ks:ContMDiffAt STModel STModel ∞ K.symm (e p.val):=contMDiffAt_iff_contDiffAt.mpr smooth
  let idx:=K.symm∘e
  have ic:ContMDiffAt STModel STModel ∞ idx p.val:=ks.comp p.val ec
  have iz:idx p.val=z:=back
  have obs:ContMDiffAt STModel 𝓘(ℝ,F) ∞ (fun y=>P (W.read y).val) (idx p.val):=by
    rw [iz];exact contMDiffAt_iff_contDiffAt.mpr (reg.contDiffAt (W.dom_open.mem_nhds zd))
  have ct:Tendsto idx (𝓝 p.val) (𝓝 z):=by simpa only [iz] using ic.continuousAt.tendsto
  have eq:P=ᶠ[𝓝 p.val]((fun y=>P (W.read y).val)∘idx):=by
    filter_upwards [(isOpen_extChartAt_source (I:=STModel) p.val).eventually_mem (mem_extChartAt_source p.val),ec.continuousAt.eventually (K.open_target.eventually_mem target),ct.eventually (W.dom_open.eventually_mem zd)] with w ew ek iw
    have ex:e (W.read (idx w)).val=e w:=(read (idx w)).symm.trans (K.right_inv ek)
    have y:(W.read (idx w)).val=w:=(e.left_inv (W.physical _ iw)).symm.trans ((congrArg e.symm ex).trans (e.left_inv ew))
    exact congrArg P y.symm
  exact (obs.comp p.val ic).congr_of_eventuallyEq eq

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_physical_stationary_box_has_a_true_smooth_local_inverse_at_each_point_from_its_full_rank_four_jets
#print axioms EMClassification.Tod3.Recovery.kn_actual_smoothness_of_a_scalar_in_one_actual_full_rank_stationary_box_is_smoothness_of_that_same_original_spacetime_scalar_at_the_marked_event
