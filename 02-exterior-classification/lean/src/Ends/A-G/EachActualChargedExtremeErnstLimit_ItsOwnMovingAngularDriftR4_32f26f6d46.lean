import C30RSeatEndsTheActualDeformedNormalFactorOfTheSameChargedScreenHasVanishingDriftDerivativeAndItsOwnPhysicalWeightedAngularDivergenceInTheExactPowerBarrierCoordinatesR2
import C30RSeatEndsTheExactFourDimensionalOriginalChargedBarrierMatrixAndItsOwnInverseHaveAllTheTrueSpatialAndTimeDerivativesOnTheSameNativePositiveAngularBallR3
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))

theorem every_actual_canonical_extreme_horizon_comparison_gives_the_true_positive_graph_pressure_and_opposite_mean_curvature_margins_on_the_same_whole_native_ratio_shell
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (P:ℝ→C→C)(up:Bool)
 (ps:ContMDiff (RModel.prod PC) PC ∞ (fun v:ℝ×C=>P (orientedStationaryTime up v.1) v.2))(p0:∀x,P (orientedStationaryTime up 0) x=x)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(fs:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
 (init:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (read:∀i x:C,x∈(chartAt Ω i).source→chartAt Ω i x∈Metric.ball (chartAt Ω i i) (A i).d→
 mfderiv PC PC (chartAt Ω i) x (W x)=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) (chartAt Ω i x))
 (comm:∀s t x,Φ (P (orientedStationaryTime up s) x,t)=P (orientedStationaryTime up s) (Φ (x,t)))(inv:∀t x,Γ (Φ (x,t))=Γ x)
 (iso:∀t x u v,actualOriginalChargedTangentGram A (Φ (x,t)) (mfderiv PC PC (fun z=>Φ (z,t)) x u) (mfderiv PC PC (fun z=>Φ (z,t)) x v)=actualOriginalChargedTangentGram A x u v)
 (pot:C→Ω₃)(pS:ContMDiff PC 𝓘(ℝ,Ω₃) ∞ pot)(pI:∀t x,pot (Φ (x,t))=pot x)
 (s:ℝ)(ss:s∈Icc (0:ℝ) 1)(i:C)(z:E)(live:chargedGaussianAngleProjection z∈Metric.ball (chartAt Ω i i) (A i).d)
 (p b a Γmax:ℝ)(p₀:0<p)(p₁:p<1)(b₀:0<b)(a₀:0≤a)(small:a≤1/(4*(b*p+1)))
 (band:axisRead 1 z∈Icc (1/2:ℝ) 2):
 let e:=chartAt Ω i
 let y:=chargedGaussianAngleProjection z
 let Pt:=fun v:ℝ×C=>P (orientedStationaryTime up v.1) v.2
 let X:=fun x:C=>mfderiv RModel PC (fun t:ℝ=>Pt (t,x)) 0 (1:ℝ)
 let q:=fun x:C=>actualOriginalChargedTangentGram A x (X x) (X x)
 let Hs:=fun x:C=>actualExtremeSharpCanonicalAngularWeight s (q x) (pot x).1 (pot x).2.1 (pot x).2.2
 let Γs:=fun y:Ω=>Hs (e.symm y)*Γ (e.symm y)
 let model:Cov2:=originalSharpExtremePhysicalLimit A Γ pot P up i s
 let c:=b*p*(2-p)/(2*Real.sqrt Γmax)
 let slope:=fun (a:ℝ)(u:E)(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope b p a (u 1) else 0
 Γs y≤Γmax→0<c ∧ (3/4:ℝ)/(Γs y*(z 1)^2)≤stationaryGraphPressure model (slope a) z ∧
 (3/4:ℝ)/(Γs y*(z 1)^2)≤stationaryGraphPressure model (slope (-a)) z ∧
 chartVectorDivergence model (stationaryGraphNormalCoord model (slope a)) z≤ -c*a ∧
 c*a≤ chartVectorDivergence model (stationaryGraphNormalCoord model (slope (-a))) z:=by
 intro e y Pt X q Hs Γs model c slope bound
 let op:=Metric.ball (e i) (A i).d
 let V:=fun y:Ω=>fderiv ℝ (fun u:ℝ×Ω=>e (Pt (u.1,e.symm u.2))) (0,y) (1,0)
 let g:=fun y:Ω=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let gs₁:=fun y:Ω=> Hs (e.symm y) • c30rTod5NativeSharpEndScreen (g y) (V y) ((1-s)/(1+s))
 let B:=fun y:Ω=>originalCountedBarrierScreenMatrix (gs₁ y)
 let d:=fun y:Ω=>Real.sqrt (originalSharpAngularGramDet (gs₁ y))
 let dM:=fun y:Ω=>Real.sqrt (B y).det
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
 let L:=fun y:Ω=>let t:=pot (e.symm y);actualExtremeSharpCanonicalAngularWeight s (g y (V y) (V y)) t.1 t.2.1 t.2.2
 have eqL(x:Ω)(hx:x∈op):L x=Hs (e.symm x):=by
   have v:=the_same_genuine_stationary_angular_generator_on_a_true_degenerate_horizon_has_its_smooth_nonnegative_square_in_the_actual_charged_angular_frame A owns Γ gs gp pde Pt ps p0 i x hx
   have hit:q (e.symm x)=g x (V x) (V x):=Filter.Eventually.self_of_nhds (x:=x) (p:=fun a:Ω=>q (e.symm a)=g a (V a) (V a)) v.1
   dsimp only [L,Hs];rw [hit]
 have data (a:Ω)(ha:a∈op):
     0<Γs a ∧ 0<d a ∧ DifferentiableAt ℝ Γs a ∧ DifferentiableAt ℝ d a ∧ DifferentiableAt ℝ w a ∧
       fderiv ℝ Γs a (w a)=0 ∧ c30rTod5ActualPlaneVectorDivergence (fun y=>d y • w y) a=0:=
   the_actual_canonical_dilaton_and_its_own_extreme_screen_area_and_drift_satisfy_every_physical_density_derivative_needed_by_the_original_power_barrier_at_each_positive_launch A owns Γ gs gp pde Pt ps p0 W Φ fs init curve read comm inv iso pot pS pI s ss i a ha
 let O:Set E:={a|0<axisRead 1 a ∧ chargedGaussianAngleProjection a∈op}
 have oo:IsOpen O:=((axisRead 1).continuous.isOpen_preimage _ isOpen_Ioi).inter
    (((axisRead 2).continuous.prodMk (axisRead 3).continuous).isOpen_preimage _ Metric.isOpen_ball)
 have zO:z∈O:=⟨lt_of_lt_of_le (by norm_num) band.1,live⟩
 have detReal (x:Ω)(hx:x∈op): (B x).det=originalSharpAngularGramDet (gs₁ x):=by
   let Z:=originalChargedNativePhaseVector (0,1,x)
   have yz:chargedGaussianAngleProjection Z=x:=by ext <;>simp [Z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   have rz:axisRead 1 Z=1:=by simp [Z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
   have dt:=(the_actual_charged_power_barrier_matrix_owns_its_metric_and_inverse_jets_on_the_whole_native_positive_ratio_room_and_uses_the_exact_physical_screen_area A owns Γ gs gp pde P up ps p0 pot pS i s ss Z (rz.symm ▸ zero_lt_one) (yz.symm ▸ hx)).2.2.2
   change (originalCountedBarrierScreenMatrix (L (chargedGaussianAngleProjection Z) • c30rTod5NativeSharpEndScreen (g (chargedGaussianAngleProjection Z)) (V (chargedGaussianAngleProjection Z)) ((1-s)/(1+s)))).det=originalSharpAngularGramDet (L (chargedGaussianAngleProjection Z) • c30rTod5NativeSharpEndScreen (g (chargedGaussianAngleProjection Z)) (V (chargedGaussianAngleProjection Z)) ((1-s)/(1+s))) at dt
   rw [yz,eqL x hx] at dt;exact dt
 have ar:(dM=ᶠ[𝓝 y] d):=by
   filter_upwards [Metric.isOpen_ball.mem_nhds live] with x hx
   exact congrArg Real.sqrt (detReal x hx)
 have native (u:E)(hu:u∈O):model u=c30rTod5DegenerateStationaryPhysicalMatrix (Γs (chargedGaussianAngleProjection u)) (axisRead 1 u) (B (chargedGaussianAngleProjection u)) (c30rTod5DegenerateAngleSlots (w (chargedGaussianAngleProjection u))) (c30rTod5DegenerateAngleSlots 0):=by
   let a:=chargedGaussianAngleProjection u
   have v:=the_same_genuine_charged_end_in_its_unchanged_receiving_chart_reads_exactly_its_canonical_curvature_barrier_model_at_every_time A Γ pot P up i s u
   change model u=c30rTod5DegenerateStationaryPhysicalMatrix (L a*Γ (e.symm a)) (axisRead 1 u)
    (originalCountedBarrierScreenMatrix (L a • c30rTod5NativeSharpEndScreen (g a) (V a) ((1-s)/(1+s)))) (c30rTod5DegenerateAngleSlots (w a)) (c30rTod5DegenerateAngleSlots 0) at v
   rw [eqL a hu.2] at v;exact v
 have pos(u:E)(hu:u∈O):let x:=chargedGaussianAngleProjection u;0<Γs x ∧ 0<(B x).det ∧ 0<axisRead 1 u:=by
   let x:=chargedGaussianAngleProjection u
   have ds:=data x hu.2
   exact ⟨ds.1,(detReal x hu.2).symm ▸ (Real.sqrt_pos.mp ds.2.1),hu.1⟩
 have raw:=the_actual_charged_power_barrier_matrix_owns_its_metric_and_inverse_jets_on_the_whole_native_positive_ratio_room_and_uses_the_exact_physical_screen_area A owns Γ gs gp pde P up ps p0 pot pS i s ss z zO.1 live
 have ds:=data y live
 have wh:(fun a:Ω=>dM a • w a)=ᶠ[𝓝 y]fun a=>d a • w a:=by filter_upwards [ar] with a eq;rw [eq]
 have dh:c30rTod5ActualPlaneVectorDivergence (fun a:Ω=>dM a • w a) y=0:=by
   unfold c30rTod5ActualPlaneVectorDivergence;rw [wh.fderiv_eq];exact ds.2.2.2.2.2.2
 have dh0:c30rTod5ActualPlaneVectorDivergence (fun a:Ω=>dM a • (0:Ω)) y=0:=by simp [c30rTod5ActualPlaneVectorDivergence]
 exact c30rTod5_the_original_scaled_degenerate_power_heights_give_their_own_actual_pressure_and_both_full_curvature_margins
   model O oo z zO Γs B w (fun _=>0) native pos raw.1 raw.2.1 raw.2.2.1 y rfl
   ds.2.2.1 (ds.2.2.2.1.congr_of_eventuallyEq ar) ds.2.2.2.2.1 (differentiableAt_const _)
   ds.2.2.2.2.2.1 (map_zero _) dh dh0 p b a Γmax p₀ p₁ b₀ a₀ small bound band
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_canonical_extreme_horizon_comparison_gives_the_true_positive_graph_pressure_and_opposite_mean_curvature_margins_on_the_same_whole_native_ratio_shell
