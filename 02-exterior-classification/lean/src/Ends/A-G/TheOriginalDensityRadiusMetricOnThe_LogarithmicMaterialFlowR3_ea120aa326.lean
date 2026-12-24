import C30RSeatEndsTheActualCompleteMaterialFlowCarriesItsOriginalVelocityToItselfAtTheTrueDisplacedMarkForArbitrarySignedTimeR4
import C30RSeatEndsAllOriginalChargedHorizonAngularGramsReadOneGenuineIntrinsicTangentMetricOnTheirOwnTrueGaussianScreen
import C30RSeatEndsTheActualMaterialVelocityAndSpatialJacobianOfTheTrueAllTimeDriftFlowAreReadBetweenTheDifferentRealLaunchAndReceivingAngularRooms
import TOD4_DEGENERATE_END_ACTUAL_NH_COROTATING_BOX_R4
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
/-- The input and output charts are centered independently on the same angular
manifold. Thus long drift times need no common coordinate chart: this is the
physical metric in the actual logarithmic corotation, not a formal substitution. -/
theorem an_actual_density_radius_metric_becomes_the_genuine_static_time_model_under_its_own_material_flow_in_arbitrary_true_source_and_receiver_angular_rooms
 [T2Space C] {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(start:∀x,Φ (x,0)=x)
 (curves:∀x,IsMIntegralCurve (fun s=>Φ (x,s)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
 (dens:∀t x,Γ (Φ (x,t))=Γ x)
 (iso:∀t x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,t))
   (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=actualOriginalChargedTangentGram A x u v)
 (i k:C)(p:Z)(px:0<p.2.1)(py:p.2.2∈Metric.ball (chartAt Y i i) (A i).d):
 let e:=chartAt Y i;let c:=chartAt Y k;let φ:=fun q:ℝ×Y=>c (Φ (e.symm q.2,q.1))
 let b:=actualNHCorotatingBox φ; let y:=e.symm p.2.2;let x:=Φ (y,-Real.log p.2.1)
 x∈c.source→c x∈Metric.ball (c k) (A k).d→∀u v:Z,
 actualNHSameOneNormalizedModel (originalChargedAngularGram (A k).A (chargedGaussianAngleInjection (c x))) (Γ x) p.2.1
  (chargedNativePhysicalDriftVector (A k).A (Γ ∘ c.symm) (c x)) (fderiv ℝ b p u) (fderiv ℝ b p v)=
 actualNHDegenerateStaticTimeModel (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2.2)) (Γ y) p.2.1
  (chargedNativePhysicalDriftVector (A i).A (Γ ∘ e.symm) p.2.2) u v:=by
 intro e c φ b y x hx bx u v
 let t:ℝ:= -Real.log p.2.1;let pt:ℝ×Y:=(t,p.2.2)
 let f:=fun z:C=>Φ (z,t)
 have yt:p.2.2∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall py))
 have ys:y∈e.source:=e.map_target yt
 have ey:e y=p.2.2:=e.right_inv yt
 have yb:e y∈Metric.ball (e i) (A i).d:=ey.symm ▸ py
 let D:=fderiv ℝ φ pt
 let K:Y→L[ℝ](ℝ×Y):=(0:Y→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Y)
 let L:=D.comp K
 have chart:=the_genuine_all_time_drift_flow_read_in_distinct_source_and_target_angular_charts_has_its_exact_time_velocity_and_true_transported_spatial_columns W Φ sm curves i k pt yt hx
 have velocity:D (1,0)=chargedNativePhysicalDriftVector (A k).A (Γ ∘ c.symm) (c x):=chart.2.1.trans (read k x hx bx)
 have legs(h:TangentSpace PC y):L (mfderiv PC PC e y h)=mfderiv PC PC c x (mfderiv PC PC f y h):=chart.2.2 y ys ey h
 have self:L (chargedNativePhysicalDriftVector (A i).A (Γ ∘ e.symm) p.2.2)=chargedNativePhysicalDriftVector (A k).A (Γ ∘ c.symm) (c x):=by
   have r:=read i y ys yb;rw [ey] at r
   change mfderiv PC PC e y (W y)=_ at r
   calc L _ = L (mfderiv PC PC e y (W y)):=congrArg L r.symm
        _=mfderiv PC PC c x (mfderiv PC PC f y (W y)):=legs _
        _=mfderiv PC PC c x (W x):=congrArg (mfderiv PC PC c x) (the_actual_global_material_flow_transports_its_own_material_velocity_by_its_true_spatial_derivative W Φ sm start curves grp t y)
        _=_:=read k x hx bx
 have es:ContMDiffAt PC PC ∞ e y:=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds ys)
 have ss:ContMDiffAt PC PC ∞ e.symm p.2.2:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds yt)
 let rise:=mfderiv PC PC e.symm p.2.2
 have right(a:Y):mfderiv PC PC e y (rise a)=a:=by
   have m:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (f:=(e.symm:Y→C)) (g:=(e:C→Y)) p.2.2 (es.mdifferentiableAt (by simp)) (ss.mdifferentiableAt (by simp)) a
   have eq:(e ∘ e.symm)=ᶠ[𝓝 p.2.2] (@id Y):=by filter_upwards [e.open_target.mem_nhds yt] with q hq;exact e.right_inv hq
   rw [eq.mfderiv_eq,mfderiv_id] at m;exact m.symm
 have preserve(a b:Y):originalChargedAngularGram (A k).A (chargedGaussianAngleInjection (c x)) (L a) (L b)=
     originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2.2) a b:=by
   have la:=legs (rise a);have lb:=legs (rise b);rw [right] at la lb
   have src:=every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative A i y ys yb (rise a) (rise b)
   have dst:=every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative A k x hx bx (mfderiv PC PC f y (rise a)) (mfderiv PC PC f y (rise b))
   change actualOriginalChargedTangentGram A y (rise a) (rise b)=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (e y)) (mfderiv PC PC e y (rise a)) (mfderiv PC PC e y (rise b)) at src
   have src2:actualOriginalChargedTangentGram A y (rise a) (rise b)=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2.2) a b:=by
     calc _=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (e y)) (mfderiv PC PC e y (rise a)) (mfderiv PC PC e y (rise b)):=src
          _=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2.2) (mfderiv PC PC e y (rise a)) (mfderiv PC PC e y (rise b)):=by rw [ey]
          _=_:=congrArg₂ (fun u v:Y=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2.2) u v) (right a) (right b)
   have dst2:actualOriginalChargedTangentGram A x (mfderiv PC PC f y (rise a)) (mfderiv PC PC f y (rise b))=originalChargedAngularGram (A k).A (chargedGaussianAngleInjection (c x)) (L a) (L b):=dst.trans (congrArg₂ (fun u v:Y=>originalChargedAngularGram (A k).A (chargedGaussianAngleInjection (c x)) u v) la.symm lb.symm)
   exact dst2.symm.trans ((iso t y (rise a) (rise b)).trans src2)
 have fixed:Γ x=Γ y:=dens t y
 rw [fixed]
 exact actualNH_same_coRotating_physical_pull_from_Frechet φ p px D (chart.1.differentiableAt (by simp)).hasFDerivAt L _ _ velocity (fun _=>rfl) self _ _ _ preserve u v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_density_radius_metric_becomes_the_genuine_static_time_model_under_its_own_material_flow_in_arbitrary_true_source_and_receiver_angular_rooms
