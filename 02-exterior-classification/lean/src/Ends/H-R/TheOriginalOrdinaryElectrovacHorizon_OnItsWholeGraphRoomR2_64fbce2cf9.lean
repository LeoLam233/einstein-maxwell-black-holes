import TOD6_HORIZON_GENERATOR_ACTUAL_SAME_BOX_DETA_NO_EXTRA_R2
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT

open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A single *actual* source chart pays the derivative of its induced
normal connection, its interpretation as the ambient covariant derivative
of its own normal, its nonvanishing and the electrovac horizontal
curvature identity.  No Ricci, Maxwell, zero expansion or normal
connection value is an added assumption on the ordinary horizon. -/
def ActualOrdinaryAffineNormalRoomPrice
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}{O:Set M}(D:H.ActualHorizonGraphBox p O):Prop:=
    let q:=extChartAt STModel p p
    let J:=fluxBoxFrame 1 (by norm_num)
    let X:=fun x:SpaceModel=>J (D.b x,x)
    let G:=nullFluxBoxMetric (coordTensor H.g p) q D.L
    let k:=chartGradient G (horizonActualGraphDefining D.b)
    let η:=horizonGeneratorPulledEta G X k (eAxis 0)
    ∃r>0,∀x∈ball (0:SpaceModel) r,
      ContDiffAt ℝ (1+1) X x ∧ ContDiffAt ℝ (1+1) k (X x) ∧ k (X x)≠0 ∧
      DifferentiableAt ℝ η x ∧
      (∀a:SpaceModel,normCutPullNabla G X (k∘X) x a=η x a • k (X x)) ∧
      (∃l:SpaceModel,fderiv ℝ X x l=k (X x)) ∧
      ∀l a:SpaceModel,fderiv ℝ X x l=k (X x)→
        fderiv ℝ (fun y=>η y a) x l=fderiv ℝ (fun y=>η y l) x a

theorem the_very_same_original_horizon_graph_with_its_physical_zero_area_identity_owns_its_entire_affine_normal_connection_price
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}{O:Set M}(D:H.ActualHorizonGraphBox p O)
    (zero:∀φ:M→ℝ,ContMDiff STModel 𝓘(ℝ) ∞ φ→HasCompactSupport φ→tsupport φ⊆O→
        H.actualNullAreaDistribution (chronoPast H.g H.timeDirection H.saturatedEnd) φ=0):
    ActualOrdinaryAffineNormalRoomPrice D:=by
  classical
  let q:=extChartAt STModel p p
  let J:=fluxBoxFrame 1 (by norm_num)
  let X:=fun u:SpaceModel=>J (D.b u,u)
  let G:=nullFluxBoxMetric (coordTensor H.g p) q D.L
  let k:=chartGradient G (horizonActualGraphDefining D.b)
  let η:=horizonGeneratorPulledEta G X k (eAxis 0)
  obtain ⟨r,hr,flat⟩:=D.original_same_box_generator_deta_null_contraction zero
  obtain ⟨a,ha,hb⟩:=D.actual_box_original_horizon_smooth zero
  obtain ⟨b,bp,geo⟩:=D.same_box_smooth_local_rigidity zero isOpen_ball (mem_ball_self ha) hb
  obtain ⟨c,cp,null⟩:=D.null_of_smooth_on zero isOpen_ball (mem_ball_self ha) hb
  obtain ⟨e,ep,weak⟩:=D.homogeneous_weak zero
  have Xc:Continuous X:=J.continuous.comp (D.lip.continuous.prodMk continuous_id)
  have X0:X 0=0:=by change J (D.b 0,0)=0;rw [D.center];exact J.map_zero
  obtain ⟨d,dp,loc⟩:=Metric.nhds_basis_ball.mem_iff.mp ((isOpen_ball.preimage Xc).mem_nhds
    (show X 0∈ball 0 D.R from X0.symm ▸ mem_ball_self D.radius_pos))
  let s:=min (min (min a b) (min c e)) (min d r)
  have sp:0<s:=lt_min (lt_min (lt_min ha bp) (lt_min cp ep)) (lt_min dp hr)
  have sl:s≤min (min a b) (min c e):=min_le_left _ _
  have sr:s≤min d r:=min_le_right _ _
  have sa:= (sl.trans (min_le_left _ _)).trans (min_le_left _ _)
  have sb:= (sl.trans (min_le_left _ _)).trans (min_le_right _ _)
  have sc:= (sl.trans (min_le_right _ _)).trans (min_le_left _ _)
  have se:= (sl.trans (min_le_right _ _)).trans (min_le_right _ _)
  have sd:=sr.trans (min_le_left _ _)
  have sf:=sr.trans (min_le_right _ _)
  have chart(x:SpaceModel)(hx:x∈ball (0:SpaceModel) s):q+D.L (X x)∈(extChartAt STModel p).target:=
    D.written_box _ (ball_subset_closedBall (loc (ball_subset_ball sd hx)))
  have data:=H.actual_horizon_smooth_graph_pregeo_expansion p q D.L D.b isOpen_ball
    (hb.mono (ball_subset_ball sa)) chart (fun x hx=>null x (ball_subset_ball sc hx))
    (fun φ sm supp=>weak φ sm (supp.trans (ball_subset_ball se)))
  refine ⟨s,sp,?_⟩
  intro x hx
  obtain ⟨hbx,hkx,_,hm,_⟩:=data.data x hx
  have hX:ContDiffAt ℝ (1+1) X x:=J.contDiff.contDiffAt.comp x (hbx.prodMk contDiffAt_id)
  have hk:ContDiffAt ℝ (1+1) k (X x):=hkx
  have pair(u:SpaceTimeModel):chartB G (X x) (k (X x)) u=fderiv ℝ (horizonActualGraphDefining D.b) (X x) u:=
    (hm.symm _ _).trans (chartGradient_pair G _ _ u (data.units x hx).self_of_nhds)
  have vert:chartB G (X x) (k (X x)) (eAxis 0)=1:=by rw [pair,horizon_graph_gradient_defining_vertical_unit D.b x (hbx.differentiableAt (by norm_num))]
  have nz:k (X x)≠0:=by intro h;rw [h,map_zero,ContinuousLinearMap.zero_apply] at vert;exact zero_ne_one vert
  have eqv(u:SpaceTimeModel):chartB G (X x) (k (X x)) u=0↔∃w,fderiv ℝ X x w=u:=by
    rw [pair];exact (horizon_written_graph_tangent_iff_defining_kernel D.b (hbx.differentiableAt (by norm_num)) u).symm
  have tr:=geo x (ball_subset_ball sb hx)
  refine ⟨hX,hk,nz,horizon_generator_pulledEta_differentiable G X k x (eAxis 0) (data.near x hx) hX hk (ne_of_eq_of_ne vert one_ne_zero),?_,
    (eqv _).mp (null x (ball_subset_ball sc hx)),?_⟩
  · intro a'
    apply horizon_generator_pullNabla_is_pulledEta G X k x (eAxis 0) (hX.differentiableAt (by norm_num)) (hk.differentiableAt (by norm_num)) (data.units x hx).self_of_nhds
    · exact ne_of_eq_of_ne vert one_ne_zero
    · exact fun w=>(eqv _).mpr ⟨w,rfl⟩
    · exact tr.2.2.1
  · intro l a' hl;exact sub_eq_zero.mp (flat x (ball_subset_ball sf hx) l a' hl)

/-- The actual original sign and point themselves provide the one chart.
Time reversal is precisely H.horizonTimeReverse, with the same old metric. -/
theorem both_genuine_ordinary_signs_on_the_original_horizon_have_their_local_physical_graph_and_same_normal_connection_curvature_without_an_assumed_affine_transport_law
    (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(p:M)(h:p∈(if up then H.Hplus else H.Hminus)):
    let Q:=if up then H else H.horizonTimeReverse
    ∃O:Set M,IsOpen O ∧ p∈O ∧ ∃D:Q.ActualHorizonGraphBox p O,
      D.OriginalSmoothPhysicalHorizon ∧ ActualOrdinaryAffineNormalRoomPrice D:=by
  classical
  intro Q
  have pos:p∈Q.Hplus:=by
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ h.1,H.horizonTimeReverse_chronoFuture.symm ▸ h.2⟩
    · exact h
  obtain ⟨V,vo,pv,⟨D⟩,zero⟩:=Q.original_future_horizon_box_and_zero pos.1 pos.2
  exact ⟨V,vo,pv,D,D.original_horizon_physical_rigidity_of_its_own_zero_box zero,the_very_same_original_horizon_graph_with_its_physical_zero_area_identity_owns_its_entire_affine_normal_connection_price D zero⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.both_genuine_ordinary_signs_on_the_original_horizon_have_their_local_physical_graph_and_same_normal_connection_curvature_without_an_assumed_affine_transport_law
