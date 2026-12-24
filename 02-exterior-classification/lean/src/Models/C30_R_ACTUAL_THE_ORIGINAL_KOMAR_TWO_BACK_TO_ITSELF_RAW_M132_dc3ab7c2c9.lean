import TOD2_C30R_ACTUAL_THE_TRUE_SECTION_CLOCK_AND_ORIENTED_PHYSICAL_HODGE_COMMUTE_WITH_THE_ORIGINAL_STATIONARY_FLOW_AT_ALL_TIMES_THROUGHOUT_THE_DOC_FOR_EVERY_VECTOR_AND_EVERY_INVARIANT_TWO_TENSOR_RAW_M125
import TOD4_ACTUAL_EXTERIOR_ONE_R6
import STATIONARY_GENERATOR_PUSHFORWARD
import integration_tod3.StationaryActualBoxKilling
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 ChartCovariance RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_exterior_derivative_of_any_physical_one_form_preserved_by_one_smooth_map_is_preserved_on_all_physical_tangents_at_its_original_event
    (A:ActualCovector M) (φ:M→M) (smooth:ContMDiff STModel STModel ∞ φ)
    (invariant:∀(z:M)(u:TVec z),A (φ z) (mfderiv STModel STModel φ z u)=A z u)
    (x:M) (dA:DifferentiableAt ℝ (actualCovectorChart A (φ x)) (extChartAt STModel (φ x) (φ x)))
    (u v:TVec x):
    actualExteriorOne A (φ x) (mfderiv STModel STModel φ x u) (mfderiv STModel STModel φ x v)=actualExteriorOne A x u v:=by
  let y:=φ x
  let e:=extChartAt STModel x
  let f:=extChartAt STModel y
  let c:=e x
  let P:=f ∘ (φ∘e.symm)
  let W:=e.target ∩ (φ∘e.symm) ⁻¹' f.source
  have sx:x∈e.source:=mem_extChartAt_source x
  have sy:y∈f.source:=mem_extChartAt_source y
  have back:e.symm c=x:=e.left_inv sx
  have pc:P c=f y:=by change f (φ (e.symm c))=f (φ x);rw [back]
  have openW:IsOpen W:=(smooth.continuous.comp_continuousOn (continuousOn_extChartAt_symm x)).isOpen_inter_preimage (isOpen_extChartAt_target x) (isOpen_extChartAt_source y)
  have wc:c∈W:=⟨e.map_source sx,show φ (e.symm c)∈f.source from back.symm ▸ sy⟩
  have df:ContMDiffOn STModel NativeSpaceTimeModel 2 f f.source:=by
    simpa only [f,extChartAt_source] using (contMDiffOn_extChartAt (I:=STModel) (x:=y) (n:=2))
  have de:ContMDiffOn NativeSpaceTimeModel STModel 2 e.symm e.target:=contMDiffOn_extChartAt_symm x
  have p2:ContDiffAt ℝ 2 P c:=by
    have a:=df.comp ((smooth.of_le (show (2:WithTop ENat)≤∞ by simp)).comp_contMDiffOn (de.mono (show W⊆e.target from fun _ h=>h.1))) (show MapsTo (φ∘e.symm) W f.source from fun _ h=>h.2)
    exact (contMDiffOn_iff_contDiffOn.mp a).contDiffAt (openW.mem_nhds wc)
  have jet(z:E)(hz:z∈W)(w:E):fderiv ℝ P z w=
      mfderiv STModel NativeSpaceTimeModel f (φ (e.symm z))
        (mfderiv STModel STModel φ (e.symm z) (mfderiv NativeSpaceTimeModel STModel e.symm z w)):=by
    have ds:=smooth.contMDiffAt (x:=e.symm z) |>.mdifferentiableAt (by simp)
    have bsrc:φ (e.symm z)∈f.source:=hz.2
    have h:=writtenChart_actual_chain φ x y z w hz.1 ds (by simpa only [f,extChartAt_source] using bsrc)
    change mfderiv NativeSpaceTimeModel NativeSpaceTimeModel P z w=_ at h
    rwa [mfderiv_eq_fderiv] at h
  have ag:actualCovectorChart A x=ᶠ[𝓝 c]pullChartOne P (actualCovectorChart A y):=by
    filter_upwards [openW.mem_nhds wc] with z hz
    ext w
    let a:=e.symm z
    let b:=φ a
    have bsrc:b∈f.source:=hz.2
    let L:=mfderiv NativeSpaceTimeModel STModel e.symm z
    let J:=mfderiv STModel STModel φ a
    have col:mfderiv NativeSpaceTimeModel STModel f.symm (f b) (fderiv ℝ P z w)=J (L w):=
      (congrArg (fun u:E=>mfderiv NativeSpaceTimeModel STModel f.symm (f b) u) (jet z hz w)).trans (physicalTangent_chart_right_inverse_at_source y b bsrc _)
    change A a (L w)=A (f.symm (f b)) (mfderiv NativeSpaceTimeModel STModel f.symm (f b) (fderiv ℝ P z w))
    rw [col,f.left_inv bsrc]
    exact (invariant a _).symm
  let V:=mfderiv STModel NativeSpaceTimeModel e x
  let N:=mfderiv STModel NativeSpaceTimeModel f y
  let L:=mfderiv STModel STModel φ x
  have jc(w:TVec x):fderiv ℝ P c (V w)=N (L w):=by
    have g:=jet c wc (V w)
    have h:mfderiv NativeSpaceTimeModel STModel e.symm c (V w)=w:=physicalTangent_chart_right_inverse_at_source x x sx w
    rw [h,back] at g
    exact g
  have dd:DifferentiableAt ℝ (actualCovectorChart A y) (P c):=pc.symm ▸ dA
  have p:=exteriorOneAt_pull P (actualCovectorChart A y) c (V u) (V v) p2 dd
  rw [←exteriorOneAt_of_germ _ _ _ ag,pc,jc,jc] at p
  exact (actualExteriorOne_eval A y (L u) (L v)).trans (p.symm.trans (actualExteriorOne_eval A x u v).symm)

theorem kn_actual_the_physical_stationary_metric_and_its_actual_generator_make_their_own_original_Komar_curvature_and_its_oriented_Hodge_dual_stationary_under_the_full_true_flow_on_all_genuine_DOC_tangents
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside):
    let K:=actualOriginalKillingTensor H
    let B:=actualOrientedDual o H.g K
    (∀(t:ℝ)(x:M)(u v:TVec x),K (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=K x u v) ∧
      ∀(t:ℝ)(x:M),x∈H.outside→∀u v:TVec x,B (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=B x u v:=by
  intro K B
  let A:=fun y:M=>H.g y (H.T y)
  have rk(t:ℝ)(x:M)(u v:TVec x):K (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=K x u v:=by
    let y:=H.flow.eval t x
    have sy:y∈(extChartAt STModel y).source:=mem_extChartAt_source y
    apply kn_actual_the_true_exterior_derivative_of_any_physical_one_form_preserved_by_one_smooth_map_is_preserved_on_all_physical_tangents_at_its_original_event A (H.flow.eval t) (H.metric_stationary t).1 _ x _ u v
    · intro z w
      have T:=stationaryGenerator_pushforward H.flow H.T H.complete_generator t z ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
      change H.g (H.flow.eval t z) (H.T (H.flow.eval t z)) _=H.g z (H.T z) w
      rw [←T]
      exact ((H.metric_stationary t).2 z _ _).symm
    · exact actualPhysicalOneCoord_differentiable H H.g H.g_smooth y _ ((extChartAt STModel y).map_source sy)
  exact ⟨rk,kn_actual_the_original_stationary_flow_preserves_the_genuine_oriented_spacetime_Hodge_dual_of_every_source_two_tensor_invariant_on_the_actual_DOC_at_all_real_times_and_on_all_physical_tangents H o K (fun t x _ u v=>rk t x u v)⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_physical_stationary_metric_and_its_actual_generator_make_their_own_original_Komar_curvature_and_its_oriented_Hodge_dual_stationary_under_the_full_true_flow_on_all_genuine_DOC_tangents
