import C30RSeatEndsTheCompleteMaterialDriftFlowOfTheOriginalSolenoidalDensityPreservesItsVeryOwnPhysicalAngularMetricOnAllTangentPairsAtAllActualTimesR7
import C30RSeatEndsTheSameOriginalCountedZeroGravityExponentialHasItsRealNormalizedDensityRadialEndModelOnEveryTimeRadiusAndAngularTangentPairR2
import C30RSeatEndsTheTrueDensityOfTheActualExtremeScreenIsUnchangedForAllTimesOfItsOwnPhysicalRaisedDriftFlowIncludingOnVacuumAnglesR2
import C30RSeatEndsTheOriginalDensityRadiusMetricOnTheGenuineMovingCompactAngleIsExactlyItsStaticTimeModelAfterTheTrueLogarithmicMaterialFlowR3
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

/-- One and the same limiting physical four-tensor is read on the true
Fréchet derivative of the full coordinate change, not on formal radial
and angular substitutions made in different reference rooms. -/
def OriginalActualCorotatingChargedGaussianMetric
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)(Φ:C×ℝ→C):Prop:=
 ∀(i k:C)(p:Z),0<p.2.1→p.2.2∈Metric.ball (chartAt Y i i) (A i).d→
 let e:=chartAt Y i;let c:=chartAt Y k;let y:=e.symm p.2.2;let x:=Φ (y,-Real.log p.2.1)
 let φ:=fun q:ℝ×Y=>c (Φ (e.symm q.2,q.1))
 let b:=actualNHCorotatingBox φ
 let F:=originalChargedNativeGammaRadius (Γ ∘ c.symm) ∘ b
 x∈c.source→c x∈Metric.ball (c k) (A k).d→∀u v:Z,
 chartB (A k).A.metric (originalChargedNativePhaseVector (F p))
  (originalChargedNativePhaseVector (fderiv ℝ F p u)) (originalChargedNativePhaseVector (fderiv ℝ F p v))=
 actualNHDegenerateStaticTimeModel (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection p.2.2))
  (Γ y) p.2.1 (chargedNativePhysicalDriftVector (A i).A (Γ ∘ e.symm) p.2.2) u v

theorem the_genuine_original_einstein_maxwell_zero_gravity_screen_and_its_positive_solenoidal_density_give_its_own_complete_isometric_material_flow_and_its_full_corotating_metric_on_the_actual_composed_spacetime_jacobian
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ):
 ∃(W:(y:C)→TangentSpace PC y)(Φ:C×ℝ→C),
 (∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y)) ∧
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ ∧ (∀x,Φ (x,0)=x) ∧
 (∀x,IsMIntegralCurve (fun s=>Φ (x,s)) W) ∧ (∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)) ∧
 (∀s x,Γ (Φ (x,s))=Γ x) ∧
 (∀s x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x u) (mfderiv PC PC (fun z=>Φ (z,s)) x v)=actualOriginalChargedTangentGram A x u v) ∧
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ:=by
 classical
 obtain ⟨W,Φ,read,sm,start,curve,group⟩:=
   the_genuine_raised_gaussian_drift_of_the_original_angular_density_has_a_complete_jointly_smooth_flow_with_the_same_velocity_in_all_physical_rooms A Γ gs
 have dens(s:ℝ)(x:C):Γ (Φ (x,s))=Γ x:=by
   have h:=the_same_compact_electrovac_horizon_density_is_constant_along_all_times_of_its_actual_material_flow A owns Γ gs gp pde W read (fun s:ℝ=>Φ (x,s)) (curve x) s 0
   simpa only [start] using h
 have iso:=the_complete_flow_of_the_actual_original_charged_density_drift_is_a_genuine_all_time_isometry_of_its_own_physical_angular_metric A owns Γ gs gp pde W Φ read sm start curve group
 refine ⟨W,Φ,read,sm,start,curve,group,dens,iso,?_⟩
 intro i k p px py e c y x φ b F hx bx u v
 let f:=originalChargedNativeGammaRadius (Γ ∘ c.symm)
 have yt:p.2.2∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall py))
 have ct:c x∈c.target:=c.map_source hx
 have bangle:(b p).2.2=c x:=rfl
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
 have db:DifferentiableAt ℝ b p:=( (fst p).sub invD).prodMk ((radius p).prodMk cq)
 have dg:DifferentiableAt ℝ (Γ ∘ c.symm) (b p).2.2:=by
   rw [bangle]
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp (c x) ((contMDiffOn_chart_symm (I:=PC) (x:=k)).contMDiffAt (c.open_target.mem_nhds ct)))).differentiableAt (by simp)
 have dgA:DifferentiableAt ℝ ((Γ ∘ c.symm) ∘ (fun q:Z=>q.2.2)) (b p):=DifferentiableAt.comp (g:=Γ ∘ c.symm) (f:=fun q:Z=>q.2.2) (b p) dg (angle (b p))
 have df:DifferentiableAt ℝ f (b p):=(fst (b p)).prodMk ((dgA.mul (radius (b p))).prodMk (angle (b p)))
 have chain:fderiv ℝ F p=(fderiv ℝ f (b p)).comp (fderiv ℝ b p):=fderiv_comp p df db
 have rb:=radial k (b p) (bangle.symm ▸ bx) (fderiv ℝ b p u) (fderiv ℝ b p v)
 change _=actualNHSameOneNormalizedModel (originalChargedAngularGram (A k).A (chargedGaussianAngleInjection (c x))) (Γ (c.symm (c x))) p.2.1
   (chargedNativePhysicalDriftVector (A k).A (Γ ∘ c.symm) (c x)) (fderiv ℝ b p u) (fderiv ℝ b p v) at rb
 rw [c.left_inv hx] at rb
 have co:=an_actual_density_radius_metric_becomes_the_genuine_static_time_model_under_its_own_material_flow_in_arbitrary_true_source_and_receiver_angular_rooms A Γ W Φ read sm start curve group dens iso i k p px py hx bx u v
 rw [chain]
 exact rb.trans co
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_original_einstein_maxwell_zero_gravity_screen_and_its_positive_solenoidal_density_give_its_own_complete_isometric_material_flow_and_its_full_corotating_metric_on_the_actual_composed_spacetime_jacobian
