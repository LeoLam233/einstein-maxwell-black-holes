import C30RSeatEndsTheLimitingGaussianMetricAndFaradayTensorAcceptTheActualMovingLaunchTimeAndRadiusAndTheIntrinsicAngularDerivativeOnAllFourColumnsOfOnePhysicalRecutR4
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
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

local notation "Z" => actualNHSpacetimePhase Y

def nativeAnnularClock (z:E):ℝ:=axisRead 0 z-1/(axisRead 1 z)
def nativeAnnularAngle (i:C)(Φ:C×ℝ→C)(s:ℝ)(z:E):C:=
 Φ ((chartAt Y i).symm (chargedGaussianAngleProjection z),s-Real.log (axisRead 1 z))
def nativeAnnularGaussianRadius(i:C)(Γ:C→ℝ)(z:E):ℝ:=
 Γ ((chartAt Y i).symm (chargedGaussianAngleProjection z))*axisRead 1 z

/-- Write both limiting tensors intrinsically at the actual receiver at
zero constant phase. These functions depend on the point of the original
launch chart, not on a choice of receiving chart or bounded representative. -/
def actualCorotatingLimitingMetric {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(i:C):Cov2:=
 fun z a b=>
  let X:=nativeAnnularAngle i Φ 0
  let V:=fderiv ℝ nativeAnnularClock z
  let du:=mfderiv NativeSpaceTimeModel PC X z
  let ar:=axisRead 1 z
  Γ (X z)*(V (eAxis a)*axisRead 1 (eAxis b)+V (eAxis b)*axisRead 1 (eAxis a)-ar^2*V (eAxis a)*V (eAxis b))+
   actualOriginalChargedTangentGram A (X z)
     (du (eAxis a)+(ar*V (eAxis a)) • W (X z)) (du (eAxis b)+(ar*V (eAxis b)) • W (X z))

def actualCorotatingLimitingFaraday {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)(Φ:C×ℝ→C)(i:C):Cov2:=
 fun z a b=>
 let X:=nativeAnnularAngle i Φ 0
 let V:=fderiv ℝ nativeAnnularClock z
 let R:=nativeAnnularGaussianRadius i Γ
 let du:=mfderiv NativeSpaceTimeModel PC X z
 genuineIntrinsicMaterialFaraday (actualOriginalChargedElectricScalar A) (actualOriginalChargedMagneticForm A) (R z) (X z)
  (V (eAxis a)) (fderiv ℝ R z (eAxis a)) (du (eAxis a))
  (V (eAxis b)) (fderiv ℝ R z (eAxis b)) (du (eAxis b))

theorem the_true_limiting_metric_and_Faraday_tensor_of_the_actual_corotating_launch_annulus_are_the_same_in_every_bounded_phase_and_its_own_genuine_receiving_angle_room
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
 (inv:∀s y,Γ (Φ (y,s))=Γ y)
 (iso:∀s x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x u) (mfderiv PC PC (fun z=>Φ (z,s)) x v)=actualOriginalChargedTangentGram A x u v)
 (i k:C)(s:ℝ)(z:E)(rp:0<axisRead 1 z)(launch:chargedGaussianAngleProjection z∈(chartAt Y i).target)
 (arrive:nativeAnnularAngle i Φ s z∈(chartAt Y k).source)(ball:chartAt Y k (nativeAnnularAngle i Φ s z)∈Metric.ball (chartAt Y k k) (A k).d):
 let F:=fun x:E=>actualChargedCorotatingReceiver i k Γ Φ (s,x)
 actualCoordinatePull F (A k).A.metric z=actualCorotatingLimitingMetric A Γ W Φ i z ∧
 actualCoordinatePull F (A k).A.field z=actualCorotatingLimitingFaraday A Γ Φ i z:=by
 intro F
 let e:=chartAt Y i;let c:=chartAt Y k
 let u:=fun z:E=>e.symm (chargedGaussianAngleProjection z)
 let t:=nativeAnnularClock;let r:=axisRead 1;let rr:=nativeAnnularGaussianRadius i Γ
 let X:=nativeAnnularAngle i Φ 0;let S:=nativeAnnularAngle i Φ s
 let f:=fun y:C=>Φ (y,s)
 let m:=mfderiv PC PC f (X z)
 let B:=mfderiv NativeSpaceTimeModel PC X z
 have fS:ContMDiff PC PC ∞ f:=sm.comp (contMDiff_id.prodMk contMDiff_const)
 have ur:ContMDiffAt NativeSpaceTimeModel PC ∞ u z:=
  ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds launch)).comp z (contMDiffAt_iff_contDiffAt.mpr chargedGaussianAngleProjection.contDiff.contDiffAt)
 have oneD:DifferentiableAt ℝ (fun _:E=>(1:ℝ)) z:=differentiableAt_const _
 have invD:DifferentiableAt ℝ (fun v:E=>(1:ℝ)/r v) z:=by simpa only [one_div] using (r.differentiableAt (x:=z)).fun_inv rp.ne'
 have ht:DifferentiableAt ℝ t z:=(axisRead 0).differentiableAt.sub invD
 have hrr:DifferentiableAt ℝ rr z:=((contMDiffAt_iff_contDiffAt.mp ((gs _).comp z ur)).differentiableAt (by simp)).mul r.differentiableAt
 have mc(a:ℝ):ContMDiffAt NativeSpaceTimeModel PC ∞ (nativeAnnularAngle i Φ a) z:=
   sm.contMDiffAt.comp z (ur.prodMk (contMDiffAt_iff_contDiffAt.mpr
    (contDiffAt_const.sub (r.contDiff.contDiffAt.log rp.ne'))))
 have sx:MDifferentiableAt NativeSpaceTimeModel PC S z:=(mc s).mdifferentiableAt (by simp)
 have move:S=f ∘ X:=by
   funext v;change Φ (u v,s-Real.log (r v))=Φ (Φ (u v,0-Real.log (r v)),s)
   rw [←grp];congr 2 <;>ring
 have val:S z=f (X z):=congrFun move z
 have dw(v:E):mfderiv NativeSpaceTimeModel PC S z v=m (B v):=by
   rw [move];exact mfderiv_comp_apply (I:=NativeSpaceTimeModel) (I':=PC) (I'':=PC) z ((fS _).mdifferentiableAt (by simp)) ((mc 0).mdifferentiableAt (by simp)) v
 have st:m (W (X z))=W (f (X z)):=the_actual_global_material_flow_transports_its_own_material_velocity_by_its_true_spatial_derivative W Φ sm init ic grp s (X z)
 have FF:F=(fun p:E=>originalChargedNativePhaseVector (nativeAngularFlightCoordinates k t (fun w=>Γ (S w)*r w) S p)):=by
   funext v;change originalChargedNativePhaseVector (t v,Γ (u v)*r v,c (S v))=originalChargedNativePhaseVector (t v,Γ (Φ (u v,s-Real.log (r v)))*r v,c (S v))
   rw [inv]
 have df:DifferentiableAt ℝ F z:=((the_actual_compact_phase_angular_recut_is_jointly_smooth_in_its_original_source_and_receiver_charts_on_each_positive_ratio_window Γ gs W Φ sm ic i k (s,z) rp launch arrive).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
 have per:= (the_actual_four_dimensional_gaussian_Faraday_limit_survives_every_true_global_material_angular_time_on_all_legs_of_any_two_original_receiving_charts A owns Γ gs gp pde W Φ read sm init ic grp).1 s (X z)
 constructor
 · ext a b
   rw [actual_coordinatePull_chartB F _ z df,FF,the_same_limiting_material_metric_of_any_real_angular_flight_is_the_radial_model_on_its_actual_intrinsic_spacetime_columns A Γ gs W read radial k t r S z ht r.differentiableAt sx arrive ball]
   change _=Γ (X z)*_+actualOriginalChargedTangentGram A (X z) _ _
   rw [r.hasFDerivAt.fderiv,dw,dw,val]
   have de:Γ (f (X z))=Γ (X z):=inv s (X z)
   rw [de,←st,←map_smul,←map_add,←map_smul,←map_add]
   exact congrArg (_ + ·) (iso s (X z) _ _)
 · ext a b
   rw [actual_coordinatePull_chartB F _ z df]
   have F₂:F=fun p:E=>originalChargedNativePhaseVector (nativeAngularFlightCoordinates k t rr S p):=rfl
   rw [F₂,the_same_limiting_material_Faraday_form_of_a_true_angular_flight_is_its_intrinsic_radial_electric_wedge_and_magnetic_form_on_all_four_columns A (fun k=>(owns k).2) k t rr S z ht hrr sx arrive ball]
   rw [dw,dw,val]
   exact per (t z) (rr z) _ _ _ _ _ _
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_limiting_metric_and_Faraday_tensor_of_the_actual_corotating_launch_annulus_are_the_same_in_every_bounded_phase_and_its_own_genuine_receiving_angle_room
