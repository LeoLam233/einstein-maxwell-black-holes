import TOD6_OTHER_END_ACTUAL_THE_TWO_ACTUAL_GENERATOR_LABELS_ARE_CONSTANT_ALONG_EVERY_PHYSICAL_NULL_ARC_ON_THE_ORIGINAL_HORIZON_IN_THE_SAME_GENUINE_LOCAL_ANGULAR_BOX_INCLUDING_CORNERED_ENDPOINTS_R5
import DOC_ACTUAL_END_METRIC_READ_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.ActualHorizonGraphBox.two_physical_events_joined_by_any_original_null_arc_in_one_actual_ordinary_room_have_the_same_genuine_generator_label
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} {V:Set M}
    (D:H.ActualHorizonGraphBox p V) (rig:D.OriginalSmoothPhysicalHorizon)
    (W:SpaceTimeModel→OriginalGeneratorTubeParameters) (ws:ContDiffAt ℝ (1+1) W 0)
    (speed:let e:=extChartAt STModel p
      let f:=horizonActualGraphDefining D.b
      let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
      ∀ᶠ y:SpaceTimeModel in 𝓝 0,f y=0→fderiv ℝ W y (chartGradient G f y)=(1,(0,0))):
    let e:=extChartAt STModel p
    let label:=fun q:M=>(W (D.L.symm (e q-e p))).2.1
    ∃ O:Set M,IsOpen O ∧ p∈O ∧ ∀ (a b:ℝ),a≤b→∀ γ:ℝ→M,
      ContinuousOn γ (Icc a b)→MapsTo γ (Icc a b) O→MapsTo γ (Icc a b) H.HplusClosed→
      (∀t∈Ioo a b,MDifferentiableAt RModel STModel γ t ∧ H.g (γ t) (velocity γ t) (velocity γ t)=0)→
      label (γ b)=label (γ a):=by
  let e:=extChartAt STModel p
  let z:=e p
  let N:=fun q:M=>D.L.symm (e q-z)
  let G:=nullFluxBoxMetric (coordTensor H.g p) z D.L
  obtain ⟨r,hr,arc⟩:=D.the_two_genuine_screen_readings_are_constant_on_every_actual_null_horizon_arc_in_one_common_native_box_without_pregeodesicity rig W ws speed
  have nc(q:M)(hq:q∈e.source):ContinuousAt N q:=by
    have c:ContinuousAt e q:=(continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hq)
    exact D.L.symm.continuous.continuousAt.comp (c.sub continuousAt_const)
  let O:=e.source ∩ N ⁻¹' ball (0:SpaceTimeModel) r
  have op:IsOpen O:=by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    exact Filter.inter_mem ((isOpen_extChartAt_source p).mem_nhds hq.1) ((nc q hq.1).eventually (isOpen_ball.mem_nhds hq.2))
  have np:N p=0:=by change D.L.symm (z-z)=0;rw [sub_self,map_zero]
  have back(q:M)(hq:q∈e.source):e.symm (z+D.L (N q))=q:=by
    change e.symm (z+D.L (D.L.symm (e q-z)))=q
    rw [D.L.apply_symm_apply,show z+(e q-z)=e q by abel,e.left_inv hq]
  refine ⟨O,op,⟨mem_extChartAt_source p,np.symm ▸ mem_ball_self hr⟩,?_⟩
  intro a b ab γ cg box sheet jet
  let c:=N ∘ γ
  let u:=fun t:ℝ=>D.L.symm (chartForward p (γ t) (velocity γ t))
  have c0:ContinuousOn c (Icc a b):=by
    apply ContinuousOn.comp (f:=γ) (g:=N) (s:=Icc a b) (t:=e.source)
    · exact fun q hq=>(nc q hq).continuousWithinAt
    · exact cg
    · exact fun t ht=>(box ht).1
  have trueFace(t:ℝ)(ht:t∈Icc a b):e.symm (z+D.L (c t))∈H.HplusClosed:=by
    change e.symm (z+D.L (N (γ t)))∈H.HplusClosed
    rw [back (γ t) (box ht).1];exact sheet ht
  apply arc a b ab c u c0 (fun _ ht=>(box ht).2) trueFace
  intro t ht
  obtain ⟨d,n⟩:=jet t ht
  have hq:γ t∈e.source:=(box (Ioo_subset_Icc_self ht)).1
  have ec:MDifferentiableAt STModel STModel e (γ t):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hq)
  have de:DifferentiableAt ℝ (e ∘ γ) t:=mdifferentiableAt_iff_differentiableAt.mp (ec.comp t d)
  have one:fderiv ℝ (e ∘ γ) t 1=chartForward p (γ t) (velocity γ t):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp t ec d]
    rfl
  have dd:HasDerivAt (e ∘ γ) (chartForward p (γ t) (velocity γ t)) t:=one ▸ de.hasFDerivAt.hasDerivAt
  refine ⟨D.L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (dd.sub_const z),?_⟩
  change chartB (nullFluxBoxMetric (coordTensor H.g p) z D.L) (D.L.symm (e (γ t)-z)) (D.L.symm _) (D.L.symm _)=0
  rw [nullFluxBoxMetric_bilinear,D.L.apply_symm_apply,D.L.apply_symm_apply,
    show z+(e (γ t)-z)=e (γ t) by abel,chartB_read_at_source _ p (γ t) hq,chartBackward_forward p (γ t) hq]
  exact n
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.two_physical_events_joined_by_any_original_null_arc_in_one_actual_ordinary_room_have_the_same_genuine_generator_label
