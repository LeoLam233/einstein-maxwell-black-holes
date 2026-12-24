import C30RSeatEndsEachOriginalDegenerateEinsteinMaxwellHorizonRoomWithItsActualSolenoidalDensitySatisfiesTheFullMetricFlowVariationLawOfItsOwnPhysicalDriftR6
import C30RSeatEndsTheSameChargedGaussianScreenAndPositiveDensityProduceACompleteSmoothMaterialDriftActionOnTheirOwnTrueCompactAngleR5
import C30RSeatEndsTheGenuineManifoldDriftActionInAnActualAngularChartHasTheSamePhysicalTimeDerivativeAndTheTrueDerivativeOnEveryTransportedTangentColumnR2
import C30RSeatEndsTheMixedTimeAndAngularDerivativeOfAnActualSmoothChartFlowIntegratesItsTrueMetricKillingEquationOnEveryMaterialTangentPairR2
import C30RSeatEndsTheActualMetricOfACompactAngularCarrierTravelsUnchangedAlongItsTrueGlobalSmoothActionWhenItsLocalTimeZeroKillingReadVanishedAtEveryPhysicalLabelR2
import C30RSeatEndsAllOriginalChargedHorizonAngularGramsReadOneGenuineIntrinsicTangentMetricOnTheirOwnTrueGaussianScreen
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

/-- No separately specified metric action is needed: the complete flow produced
by the genuine density vector transports the original tangent Gram at its moving
material point, at arbitrary positive or negative time. -/
theorem the_complete_flow_of_the_actual_original_charged_density_drift_is_a_genuine_all_time_isometry_of_its_own_physical_angular_metric
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)):
 ∀t x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,t))
   (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=actualOriginalChargedTangentGram A x u v:=by
 apply the_full_smooth_material_action_preserves_its_own_original_screen_on_all_tangent_legs_from_the_time_zero_Killing_identity_on_each_genuine_room Φ sm init grp (actualOriginalChargedTangentGram A)
 intro x u v
 let e:=chartAt Y x;let p:ℝ×Y:=(0,e x);let B:=Metric.ball (e x) (A x).d
 let f:=fun (t:ℝ)(z:C)=>Φ (z,t)
 let z:=fun (q:ℝ×Y)=>f q.1 (e.symm q.2)
 let φ:=fun(q:ℝ×Y)=>e (z q)
 let V:=chargedNativePhysicalDriftVector (A x).A (Γ ∘ e.symm)
 let G:=originalChargedAngularGram (A x).A ∘ chargedGaussianAngleInjection
 let du:=mfderiv PC PC e x u;let dv:=mfderiv PC PC e x v
 have xs:x∈e.source:=mem_chart_source _ x
 have et:e x∈e.target:=e.map_source xs
 have back:e.symm (e x)=x:=e.left_inv xs
 have z0:z p=x:=by change Φ (e.symm (e x),0)=x;rw [back,init]
 have φ0:φ p=e x:=congrArg (e:C→Y) z0
 have zc:ContinuousAt z p:=by
   apply ContinuousAt.comp (g:=Φ) (f:=fun q:ℝ×Y=>(e.symm q.2,q.1)) sm.continuous.continuousAt
   have cs:ContinuousAt (fun q:ℝ×Y=>q.2) p:=continuousAt_snd
   have cg:ContinuousAt ((e.symm:Y→C) ∘ (fun q:ℝ×Y=>q.2)) p:=(show ContinuousAt (e.symm:Y→C) p.2 from e.continuousAt_symm et).comp cs
   exact cg.prodMk (show ContinuousAt (fun q:ℝ×Y=>q.1) p from continuousAt_fst)
 have ec:ContinuousAt φ p:=(e.continuousAt (show z p∈e.source from z0.symm ▸ xs)).comp zc
 have rb:e x∈B:=Metric.mem_ball_self (A x).positive.2
 have good:∀ᶠ q in 𝓝 p,q.2∈e.target ∧ z q∈e.source ∧ φ q∈B:=by
   filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_target.mem_nhds et),
     zc.preimage_mem_nhds (e.open_source.mem_nhds (z0.symm ▸ xs)),ec.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (φ0.symm ▸ rb))] with q ht hs hb
   exact ⟨ht,hs,hb⟩
 have chart:=the_true_global_material_angular_flow_in_a_native_chart_has_its_own_physical_velocity_and_the_literal_two_transported_chart_columns W Φ sm ic x
 have goodp:=good.self_of_nhds
 have write:=chart p goodp.1 goodp.2.1
 have ode:(fun q:ℝ×Y=>fderiv ℝ φ q (1,0))=ᶠ[𝓝 p] V ∘ φ:=by
   filter_upwards [good] with q h
   exact (chart q h.1 h.2.1).2.1.trans (read x (z q) h.2.1 h.2.2)
 have equation:=each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde x (φ p) goodp.2.2
 have analytic:=the_true_two_angular_columns_of_a_smooth_chart_flow_have_zero_metric_time_derivative_when_their_own_native_velocity_satisfies_the_Killing_equation φ V G p du dv (write.1.of_le (by simp)) (equation.2.1.differentiableAt (by simp)) (equation.1.differentiableAt (by simp)) ode equation.2.2
 apply analytic.congr_of_eventuallyEq
 let line:=fun t:ℝ=>(t,e x)
 have ct:ContinuousAt line 0:=continuousAt_id.prodMk continuousAt_const
 have small:∀ᶠ t:ℝ in 𝓝 0,(line t).2∈e.target ∧ z (line t)∈e.source ∧ φ (line t)∈B:=ct.tendsto.eventually good
 filter_upwards [small] with t ht
 have orig:z (line t)=f t x:=by change f t (e.symm (e x))=f t x;rw [back]
 have origφ:φ (line t)=e (f t x):=congrArg (e:C→Y) orig
 have tangent:=(chart (line t) ht.1 ht.2.1).2.2 x xs rfl
 have gr:=every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative A x (f t x) (orig ▸ ht.2.1) (origφ ▸ ht.2.2) (mfderiv PC PC (f t) x u) (mfderiv PC PC (f t) x v)
 change actualOriginalChargedTangentGram A (f t x) (mfderiv PC PC (f t) x u) (mfderiv PC PC (f t) x v)=G (φ (line t)) (fderiv ℝ φ (line t) (0,du)) (fderiv ℝ φ (line t) (0,dv))
 rw [origφ,tangent u,tangent v]
 exact gr
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_complete_flow_of_the_actual_original_charged_density_drift_is_a_genuine_all_time_isometry_of_its_own_physical_angular_metric
