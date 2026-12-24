import C30RTod5OneActualSmoothAngularScalarHasItsOwnRaisedStationaryDriftVectorInAllTheSameChargedGaussianRoomsR2
import C30RSeatEndsTheGaussianQuadraticTimeCoefficientAndTheDriftNormOfOneGenuineDegenerateHorizonDefineOneSmoothCandidateBalanceConstantOnItsOwnEntireOriginalAngularLabel
import TOD6_OTHER_END_ACTUAL_ANY_ACTUAL_SMOOTH_ANGULAR_FIELD_ON_ONE_TRUE_SELECTED_CORNER_ROOM_OWNS_A_JOINT_LOCAL_FLOW_ON_A_SINGLE_OPEN_BOX_REMAINING_IN_THE_SAME_GEOMETRIC_GERM_R2
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Basic
open Set Function Filter Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

theorem a_smooth_native_vector_in_the_real_product_angle_plane_has_a_genuine_jointly_smooth_flow_on_a_whole_original_angle_neighborhood
 (F:Y→Y)(B:Set Y)(op:IsOpen B)(z:Y)(hz:z∈B)(fs:ContDiffOn ℝ ∞ F B):
 ∃V:Set Y,IsOpen V ∧ z∈V ∧ ∃d>0,∃φ:Y×ℝ→Y,∀q∈V,
 φ (q,0)=q ∧ ∀t∈Ioo (-d) d,φ (q,t)∈B ∧ ContDiffAt ℝ ∞ φ (q,t) ∧
 HasDerivAt (fun s=>φ (q,s)) (F (φ (q,t))) t:=by
 let Z:=EuclideanSpace ℝ (Fin 2)
 let e:Y≃L[ℝ]Z:=ContinuousLinearEquiv.ofFinrankEq (by simp [Z])
 let G:=fun x:Z=>e (F (e.symm x))
 let BB:=e.symm ⁻¹' B
 have openB:IsOpen BB:=op.preimage e.symm.continuous
 have good:∀ᶠ u in 𝓝 (e z),ContDiffAt ℝ ∞ G u ∧ u∈BB:=by
   filter_upwards [openB.mem_nhds (show e z∈BB by simpa [BB] using hz)] with q hq
   exact ⟨e.contDiff.contDiffAt.comp q ((fs.contDiffAt (op.mem_nhds hq)).comp q e.symm.contDiff.contDiffAt),hq⟩
 obtain ⟨d,dp,ψ,localFlow⟩:=a_smooth_two_dimensional_native_corner_field_and_its_actual_geometry_own_a_uniform_joint_flow_staying_in_the_same_germ_for_all_initial_labels_and_both_small_times G (e z) BB good
 let φ:=fun p:Y×ℝ=>e.symm (ψ (e p.1,p.2))
 refine ⟨e ⁻¹' ball (e z) d,isOpen_ball.preimage e.continuous,mem_ball_self dp,d,dp,φ,?_⟩
 intro q hq
 obtain ⟨start,body⟩:=localFlow (e q) hq
 refine ⟨by change e.symm (ψ (e q,0))=q;rw [start,e.symm_apply_apply],?_⟩
 intro t ht
 obtain ⟨hit,sm,vel⟩:=body t ht
 have trans:ContDiff ℝ ∞ (fun p:Y×ℝ=>(e p.1,p.2)) := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
 refine ⟨hit,?_,?_⟩
 · change ContDiffAt ℝ ∞ ((e.symm:Z→Y) ∘ ψ ∘ (fun p:Y×ℝ=>(e p.1,p.2))) (q,t)
   exact e.symm.contDiff.contDiffAt.comp (q,t) (sm.comp (q,t) trans.contDiffAt)
 · have dflow:=e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t vel
   change HasDerivAt (fun s:ℝ=>e.symm (ψ (e q,s))) (F (e.symm (ψ (e q,t)))) t
   have val:e.symm.toContinuousLinearMap (G (ψ (e q,t)))=F (e.symm (ψ (e q,t))):=e.symm_apply_apply _
   rw [val] at dflow
   convert! dflow using 0

/-- The actual vector constructed from the charged Gaussian, not an
auxiliary flow field, is a smooth section of the original tangent bundle. -/
theorem the_actual_charged_horizon_density_drift_is_one_smooth_tangent_section_and_is_read_in_every_genuine_angular_chart
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (g:C→ℝ)(gs:ContMDiff PC RModel ∞ g):
 ∃W:(y:C)→TangentSpace PC y,ContMDiff PC (ModelWithCorners.prod PC PC) ∞ (fun y=> (⟨y,W y⟩:TangentBundle PC C)) ∧
 ∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (g ∘ (chartAt Y i).symm) (chartAt Y i y):=by
 obtain ⟨W,read⟩:=c30rTod5_the_actual_first_order_stationary_drift_is_one_intrinsic_vector_in_every_angular_room_of_the_same_original_charged_horizon A g gs
 refine ⟨W,?_,read⟩;intro i
 let c:=chartAt Y i
 let v:=chargedNativePhysicalDriftVector (A i).A (g ∘ c.symm)
 have src:i∈c.source:=mem_chart_source Y i
 have live:c i∈ball (c i) (A i).d:=mem_ball_self (A i).positive.2
 have sym:ContMDiffAt PC PC ∞ c.symm (c i):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (c.open_target.mem_nhds (c.map_source src))
 have dSC:ContDiffAt ℝ ∞ (g ∘ c.symm) (c i):=contMDiffAt_iff_contDiffAt.mp ((gs _).comp _ sym)
 have vs:ContDiffAt ℝ ∞ v (c i):=(the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell (A i) (g ∘ c.symm) (c i) dSC live).2.1
 have co:ContMDiffAt PC PC ∞ c i:=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (c.open_source.mem_nhds src)
 apply (Bundle.contMDiffAt_section (F:=Y) i).2
 have gEq:(fun y:C=>(trivializationAt Y (TangentSpace PC) i ⟨y,W y⟩).2)=ᶠ[𝓝 i] v ∘ c:=by
   filter_upwards [c.open_source.mem_nhds src,co.continuousAt.eventually (isOpen_ball.mem_nhds live)] with y hy hb
   change tangentCoordChange PC y i y (W y)=v (c y)
   rw [←mfderiv_chartAt_eq_tangentCoordChange (I:=PC) hy]
   exact read i y hy hb
 exact ((contMDiffAt_iff_contDiffAt.mpr vs).comp i co).congr_of_eventuallyEq gEq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_smooth_native_vector_in_the_real_product_angle_plane_has_a_genuine_jointly_smooth_flow_on_a_whole_original_angle_neighborhood
#print axioms EMClassification.C30RSeatEnds.the_actual_charged_horizon_density_drift_is_one_smooth_tangent_section_and_is_read_in_every_genuine_angular_chart
