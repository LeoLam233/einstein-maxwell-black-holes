import C30RSeatEndsTheLimitingGaussianMetricAndFaradayTensorAcceptTheActualMovingLaunchTimeAndRadiusAndTheIntrinsicAngularDerivativeOnAllFourColumnsOfOnePhysicalRecutR4
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

local notation "Z" => actualNHSpacetimePhase Y

def genuineChargedLinearPhaseReader:E→L[ℝ]Z:=(axisRead 0).prod ((axisRead 1).prod chargedGaussianAngleProjection)

/-- The true zero constant-phase writer reads precisely the static-time
field in the original launch chart.  The local event and every input
column use the original radius and the same ordered angular coordinates. -/
theorem the_actual_zero_constant_phase_corotating_receiver_has_exactly_the_static_time_model_of_the_same_material_label_in_its_own_original_spacetime_coordinates
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)
 (W:(y:C)→TangentSpace PC y)(Φ:C×ℝ→C)
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (dens:∀t x,Γ (Φ (x,t))=Γ x)(static:OriginalActualCorotatingChargedGaussianMetric A Γ Φ)
 (i k:C)(z:E)(px:0<axisRead 1 z)(py:chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d):
 let p:=originalLinearPhaseReading z;let e:=chartAt Y i;let c:=chartAt Y k;let y:=e.symm p.2.2;let x:=Φ (y,-Real.log p.2.1)
 x∈c.source→c x∈Metric.ball (c k) (A k).d→∀a b:Ix4,
 actualCoordinatePull (fun w:E=>actualChargedCorotatingReceiver i k Γ Φ (0,w)) (A k).A.metric z a b=
 actualNHDegenerateStaticTimeModel (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2.2))
  (Γ y) p.2.1 (chargedNativePhysicalDriftVector (A i).A (Γ ∘ e.symm) p.2.2) (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b)):=by
 intro p e c y x hx bx a b
 let φ:=fun q:ℝ×Y=>c (Φ (e.symm q.2,q.1))
 let b₀:=actualNHCorotatingBox φ
 let f:=originalChargedNativeGammaRadius (Γ ∘ c.symm)
 let F:=f ∘ b₀
 let L:=genuineChargedLinearPhaseReader;let E₀:=genuineCorotatingCoordinateEncoder
 let G:=fun w:E=>actualChargedCorotatingReceiver i k Γ Φ (0,w)
 have yt:p.2.2∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall py))
 have ct:c x∈c.target:=c.map_source hx
 have bangle:(b₀ p).2.2=c x:=rfl
 have ch:=the_genuine_all_time_drift_flow_read_in_distinct_source_and_target_angular_charts_has_its_exact_time_velocity_and_true_transported_spatial_columns W Φ sm curve i k (-Real.log p.2.1,p.2.2) yt hx
 have dφ:DifferentiableAt ℝ φ (-Real.log p.2.1,p.2.2):=ch.1.differentiableAt (by simp)
 have fst(q:Z):DifferentiableAt ℝ (fun z:Z=>z.1) q:=differentiableAt_fst
 have radius(q:Z):DifferentiableAt ℝ (fun z:Z=>z.2.1) q:=differentiableAt_fst.comp q differentiableAt_snd
 have angle(q:Z):DifferentiableAt ℝ (fun z:Z=>z.2.2) q:=differentiableAt_snd.comp q differentiableAt_snd
 let qr:=fun q:Z=>(-Real.log q.2.1,q.2.2)
 have dq:DifferentiableAt ℝ qr p:=((radius p).log px.ne').neg.prodMk (angle p)
 have cq:DifferentiableAt ℝ (φ ∘ qr) p:=DifferentiableAt.comp (g:=φ) (f:=qr) p dφ dq
 have oneD:DifferentiableAt ℝ (fun _:Z=>(1:ℝ)) p:=differentiableAt_const _
 have invD:DifferentiableAt ℝ (fun q:Z=>(1:ℝ)/q.2.1) p:=by
   simpa only [one_div] using (radius p).fun_inv px.ne'
 have db:DifferentiableAt ℝ b₀ p:=( (fst p).sub invD).prodMk ((radius p).prodMk cq)
 have dg:DifferentiableAt ℝ (Γ ∘ c.symm) (b₀ p).2.2:=by
   rw [bangle]
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp (c x) ((contMDiffOn_chart_symm (I:=PC) (x:=k)).contMDiffAt (c.open_target.mem_nhds ct)))).differentiableAt (by simp)
 have dgA:DifferentiableAt ℝ ((Γ ∘ c.symm) ∘ (fun q:Z=>q.2.2)) (b₀ p):=DifferentiableAt.comp (g:=Γ ∘ c.symm) (f:=fun q:Z=>q.2.2) (b₀ p) dg (angle (b₀ p))
 have df:DifferentiableAt ℝ f (b₀ p):=(fst (b₀ p)).prodMk ((dgA.mul (radius (b₀ p))).prodMk (angle (b₀ p)))

 have dF:DifferentiableAt ℝ F p:=DifferentiableAt.comp (g:=f) (f:=b₀) p df db
 let S:=fun v:E=>Φ (e.symm (chargedGaussianAngleProjection v),-Real.log (axisRead 1 v))
 have yy:ContinuousAt (e.symm ∘ chargedGaussianAngleProjection) z:=ContinuousAt.comp (g:=e.symm) (f:=chargedGaussianAngleProjection) (e.continuousAt_symm yt) chargedGaussianAngleProjection.continuous.continuousAt
 have xx:ContinuousAt S z:=ContinuousAt.comp (g:=Φ) (f:=fun v:E=>(e.symm (chargedGaussianAngleProjection v),-Real.log (axisRead 1 v))) sm.continuous.continuousAt (yy.prodMk (((axisRead 1).continuous.continuousAt.log px.ne').neg))
 have ge:G=ᶠ[𝓝 z](E₀ ∘ (F ∘ L)):=by
   filter_upwards [xx.eventually (c.open_source.mem_nhds hx)] with v hv
   change originalChargedNativePhaseVector (_,Γ (e.symm (chargedGaussianAngleProjection v))*axisRead 1 v,c (Φ (e.symm (chargedGaussianAngleProjection v),0-Real.log (axisRead 1 v))))=
    originalChargedNativePhaseVector (_,Γ (c.symm (c (S v)))*axisRead 1 v,c (S v))
   rw [zero_sub,c.left_inv hv];unfold S;rw [dens];rfl
 have dif:(HasFDerivAt G (E₀.comp ((fderiv ℝ F p).comp L)) z):=(E₀.hasFDerivAt.comp z (dF.hasFDerivAt.comp z L.hasFDerivAt)).congr_of_eventuallyEq ge
 rw [actual_coordinatePull_chartB G _ z dif.differentiableAt,dif.fderiv,ge.self_of_nhds]
 exact static i k p px py hx bx (L (eAxis a)) (L (eAxis b))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_zero_constant_phase_corotating_receiver_has_exactly_the_static_time_model_of_the_same_material_label_in_its_own_original_spacetime_coordinates
