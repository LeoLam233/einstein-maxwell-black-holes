import C30RSeatEndsMarkedBoost
import STATIONARY_WRITTEN_CHART_CORE_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_PHYSICAL_NORMAL_CONNECTION_ON_TWO_INDEPENDENT_MOVING_CORNER_FOOT_CHARTS_PAYS_THE_ACTUAL_LOGARITHMIC_BOOST_DIFFERENTIAL_AT_ANY_REAL_STATIONARY_TIME_WITHOUT_A_COMMON_ANGULAR_PERIOD_R2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem written_stationary_derivative_at_a_true_event_transports_its_original_tangent
    (H:ClassificationInput (M:=M) (S:=S))(t:ℝ)(m m' x:M)(v:SpaceTimeModel)
    (sw:x∈(extChartAt STModel m).source)(tw:H.flow.eval t x∈(extChartAt STModel m').source):
    fderiv ℝ (H.stationWrite t m m') ((extChartAt STModel m) x) (chartForward m x v)=
       chartForward m' (H.flow.eval t x) (H.framePush t x v):=by
  let e:=extChartAt STModel m
  let I:=𝓘(ℝ,SpaceTimeModel)
  have ev:e.symm (e x)=x:=e.left_inv sw
  have diff:MDifferentiableAt STModel STModel (H.flow.eval t) x:=((H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
  have df:MDifferentiableAt STModel STModel (H.flow.eval t) (e.symm (e x)):=ev.symm ▸ diff
  have it:H.flow.eval t (e.symm (e x))∈(chartAt SpaceTimeModel m').source:=by rw [ev];simpa only [extChartAt_source] using tw
  have w:=writtenChart_actual_chain (H.flow.eval t) m m' (e x) (chartForward m x v) (e.map_source sw) df it
  dsimp only at w
  rw [mfderiv_eq_fderiv] at w
  change fderiv ℝ ((extChartAt STModel m')∘((H.flow.eval t)∘e.symm)) (e x) (chartForward m x v)=_
  apply w.trans
  change chartForward m' (H.flow.eval t (e.symm (e x))) (H.framePush t (e.symm (e x)) (mfderiv I STModel e.symm (e x) (chartForward m x v)))=_
  have undo : mfderiv I STModel e.symm (e x) (chartForward m x v) = v :=
    physicalTangent_chart_right_inverse_at_source m x sw v
  rw [ev]
  exact congrArg (fun w:SpaceTimeModel=>chartForward m' (H.flow.eval t x) (H.framePush t x w)) undo

/-- The measured cocycle is tied to the normal connection of the SAME actual
material surface. One may change the angular chart, spacetime base point and
physical registration independently on receipt. No transport identity for a
normal vector or for a second jet is an input here. Only the smooth local
coordinate readings of the material map, axes and their measured multiplier
are used. In particular no meridian, period, round sphere or normalized rate
is assumed. -/
theorem every_registered_material_time_and_two_actual_angular_writers_read_the_true_measured_original_normal_gain_with_their_own_connection_difference
    (H:ClassificationInput (M:=M) (S:=S))(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)
    {Y Z:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][NormedAddCommGroup Z][NormedSpace ℝ Z]
    (s:ℝ)(c:Y→H.originalPhysicalSeparatedDoubleSurface)(d:Z→H.originalPhysicalSeparatedDoubleSurface)
    (T:Y→Z)(y:Y):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point;let P:=H.originalDoubleKillingLabel
    let k:=fun m:X=>(B m).gaugedOutgoing (h m);let n:=fun m:X=>(B m).gaugedIncoming (h m)
    let a:=fun z:Y=>2*H.g (q (P s (c z))) (H.framePush s (q (c z)) (k (c z))) (n (P s (c z)))
    let m:=q (c y);let m':=q (d (T y));let e:=extChartAt STModel m;let f:=extChartAt STModel m'
    let j:=e∘q∘c;let j':=f∘q∘d
    let K:=fun z:Y=>chartForward m (q (c z)) (k (c z));let N:=fun z:Y=>chartForward m (q (c z)) (n (c z))
    let K':=fun z:Z=>chartForward m' (q (d z)) (k (d z));let N':=fun z:Z=>chartForward m' (q (d z)) (n (d z))
    let G:=coordTensor H.g m;let G':=coordTensor H.g m'
    ContinuousAt c y→ContinuousAt d (T y)→(∀ᶠ z in 𝓝 y,P s (c z)=d (T z))→
    DifferentiableAt ℝ T y→DifferentiableAt ℝ j y→DifferentiableAt ℝ K y→
    DifferentiableAt ℝ j' (T y)→DifferentiableAt ℝ K' (T y)→DifferentiableAt ℝ a y→
    ∀v:Y,fderiv ℝ (Real.log ∘ a) y v=
      2*chartB G (j y) (N y) (normCutPullNabla G j K y v)-
      2*chartB G' (j' (T y)) (N' (T y)) (normCutPullNabla G' j' K' (T y) (fderiv ℝ T y v)):=by
  classical
  intro X q P k n a m m' e f j j' K N K' N' G G' cc dc comp dt dj dk de dke da v
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have phase(s:ℝ)(x:X):q (P s x)=H.flow.eval s (q x):=rfl
  have frames:=(every_chosen_physical_registration_has_its_true_all_time_normal_system H B) h hp
  have act:=frames.2.1
  have center:P s (c y)=d (T y):=comp.self_of_nhds
  have tp:H.flow.eval s m=m':=(phase _ _).symm.trans (congrArg q center)
  have src:m∈e.source:=mem_extChartAt_source _
  have des:m'∈f.source:=mem_extChartAt_source _
  have srcN:∀ᶠ z in 𝓝 y,q (c z)∈e.source:=(qc.continuousAt.comp cc).eventually ((isOpen_extChartAt_source m).mem_nhds src)
  have dstN:∀ᶠ z in 𝓝 y,q (d (T z))∈f.source:=((qc.continuousAt.comp dc).comp dt.continuousAt).eventually ((isOpen_extChartAt_source m').mem_nhds des)
  have ev:∀ᶠ z in 𝓝 y,H.flow.eval s (q (c z))=q (d (T z)):=comp.mono fun z hz=>(phase _ _).symm.trans (congrArg q hz)
  have base:H.stationWrite s m m'∘j=ᶠ[𝓝 y]j'∘T:=by
    filter_upwards [ev,srcN] with z eq sw
    change f (H.flow.eval s (e.symm (e (q (c z)))))=f (q (d (T z)))
    rw [e.left_inv sw,eq]
  have pK:∀ᶠ z in 𝓝 y,fderiv ℝ (H.stationWrite s m m') (j z) (K z)=a z • K' (T z):=by
    filter_upwards [comp,ev,srcN,dstN] with z hz he sw dw
    change fderiv ℝ (H.stationWrite s m m') ((extChartAt STModel m) (q (c z))) (chartForward m (q (c z)) (k (c z))) = _
    rw [written_stationary_derivative_at_a_true_event_transports_its_original_tangent H s m m' (q (c z)) (k (c z)) sw (he.symm ▸ dw)]
    have original:H.framePush s (q (c z)) (k (c z))=a z • k (P s (c z)) :=(act s (c z)).2.1
    rw [original,he,hz]
    exact map_smul _ _ _
  have pN:fderiv ℝ (H.stationWrite s m m') (j y) (N y)=(a y)⁻¹ • N' (T y):=by
    change fderiv ℝ (H.stationWrite s m m') ((extChartAt STModel m) m) (chartForward m m (n (c y))) = _
    rw [written_stationary_derivative_at_a_true_event_transports_its_original_tangent H s m m' m (n (c y)) src (tp.symm ▸ des)]
    have original:H.framePush s m (n (c y))=(a y)⁻¹ • n (P s (c y)):=(act s (c y)).2.2
    rw [original,tp,center]
    exact map_smul _ _ _
  have normalized(x:X):H.g (q x) (n x) (k x)=1/2:=
    (actualMetric_symmetry H.g H.lorentz _ _ _).trans (((B x).each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis (h x) (hp x)).2)
  have pairAt (x:X)(base:M)(in_:q x∈(extChartAt STModel base).source):
      chartB (coordTensor H.g base) ((extChartAt STModel base) (q x))
        (chartForward base (q x) (n x)) (chartForward base (q x) (k x))=1/2:=by
    rw [chartB_read_at_source H.g base (q x) in_,chartBackward_forward base (q x) in_ (n x),chartBackward_forward base (q x) in_ (k x)]
    exact normalized x
  have half₀:chartB G (j y) (N y) (K y)=1/2:=pairAt (c y) m src
  have half₁:chartB G' (j' (T y)) (N' (T y)) (K' (T y))=1/2:=pairAt (d (T y)) m' des
  have outside:H.flow.eval s (e.symm (j y))∈f.source:=by
    change H.flow.eval s (e.symm (e m))∈f.source; rw [e.left_inv src,tp];exact des
  have pos:0<a y:=(act s (c y)).1
  have logarithm:=H.the_original_stationary_connection_on_the_two_moving_true_normal_frames_gives_the_logarithmic_boost_differential_as_the_source_normal_connection_minus_the_exact_angular_pullback_of_the_receiving_one s m m' j K N j' K' N' T a y v (e.map_source src) outside dj dk dt de dke da pos base pK pN (by rw [half₁];norm_num)
  dsimp only at logarithm
  change fderiv ℝ (Real.log ∘ a) y v = chartB G (j y) (N y) (normCutPullNabla G j K y v) / chartB G (j y) (N y) (K y) - chartB G' (j' (T y)) (N' (T y)) (normCutPullNabla G' j' K' (T y) (fderiv ℝ T y v)) / chartB G' (j' (T y)) (N' (T y)) (K' (T y)) at logarithm
  rw [half₀,half₁] at logarithm
  convert logarithm using 1 <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_registered_material_time_and_two_actual_angular_writers_read_the_true_measured_original_normal_gain_with_their_own_connection_difference
