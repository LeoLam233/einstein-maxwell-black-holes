import C30RSeatHorizontalRankJets
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


theorem c30rWholeOriginalChamberNear (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1):
    ∀ᶠ x in 𝓝 z,c30rInsideSource H p x ∧ c30rOriginalF H (c30rSourceRoom D p x)<1 := by
  let g:=c30rSourceMetric D p
  have d:DifferentiableAt ℝ g z:=(c30rOldDataDifferentiable D Q p z hz).fst
  have eq (x:SpaceTimeModel) (h:c30rInsideSource H p x):c30rOriginalF H (c30rSourceRoom D p x)= -g x 0 0:=by
    have st:=(c30rSourceMetricClock D p x h).symm
    exact st.trans (by simp [sharpNorm,stationTime,Matrix.mulVec,dotProduct,ite_mul,mul_ite,g])
  have a:ContinuousAt (fun x=> -g x 0 0) z:=(differentiableAt_pi.mp (differentiableAt_pi.mp d 0) 0).continuousAt.neg
  have gap:∀ᶠ x in 𝓝 z,-g x 0 0<1:=a.eventually (Iio_mem_nhds ((eq z hz).symm.trans_lt hf))
  filter_upwards [(c30rInsideSourceOpen H p).mem_nhds hz,gap] with x b k;exact ⟨b,(eq x b).trans_lt k⟩

/-- Rescaling the *actual four-dimensional* divergence of the lifted
normal in any stationary original-room gauge. All ambient inverse,
volume, and original field jets are produced; the last three inputs
only specify the regular stationary gauge in which it is measured. -/
theorem c30rOriginalRankDivergenceEqualsSharp
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z)
    (v:SpaceTimeModel→V4) (norm:∀ᶠ x in 𝓝 z,v x 0=1-c30rOriginalActiveD D Q p s x)
    (vd:∀i,DifferentiableAt ℝ (fun y=>v y i) z)
    (vt:∀ᶠ t:ℝ in 𝓝 0,v (normChartLine z (eAxis 0) t)=v z):
    let A:=c30rSourceRankField D Q p s v
    let G:=c30rGSharpFromOriginal D Q p s
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    c30rSourceL D Q p s z^(1/3:ℝ)*chartVectorDivergence A n z=
      chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) z := by
  intro A G n
  let f:=c30rHeightSlope w
  let g:=c30rSourceMetric D p
  let δ:=c30rOriginalActiveD D Q p s
  let L:=c30rSourceL D Q p s
  let nu:=stationaryGraphNormalCoord G f
  let y:=c30rSourceRoom D p z
  have gD:DifferentiableAt ℝ g z:=(c30rOldDataDifferentiable D Q p z hz).fst
  have gj:MetricJetAt g z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp gD i) j
  have φD:DifferentiableAt ℝ δ z:=c30rActiveDJet D Q p s z hz
  have lp:0<L z:=c30rTrueGlobalLPositive Q s hs y hf
  have dp:0<δ z:=by
    have proof:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 y (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q y hf)
    exact (sq_pos_of_pos proof.1).trans_le proof.2.2.1
  have Gd:DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s hs).1
  have Gj:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp Gd i) j
  have gn:(G z).det<0:=c30rTrueSharpChartNegativeDet D Q p s hs f z hz hf hp
  have iv:=nullArea_chartMetric_inverse_differentiableAt G Gj gn.ne
  have df:=differentiableAt_pi.mp (c30rPhysicalHeightHessianJet w z dd).1
  have lD:DifferentiableAt ℝ L z:=c30rGlobalLInTrueRoomDifferentiable D Q p s hs z hz hf
  have nD (i:Ix4):DifferentiableAt ℝ (fun x=>n x i) z:=c30rSharpLiftComponentsDifferentiable g G f L v s z gj iv df hp lD lp vd i
  have Aj:MetricJetAt A z:=c30rGaugeRankJetAt g v δ z gj vd φD dp.ne'
  have vol:=c30rTrueSourceFourVolumeAfterRank D Q p s hs v z hz hf norm.self_of_nhds
  have an:(A z).det<0:=vol.1.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos (Real.rpow_pos_of_pos lp _)) gn)
  have aw:=chartVolume_weighted_actual A n z Aj (c30rGaugeRankSym _ _ _ (c30rSourceMetricSym D p z)) an nD
  have gw:=chartVolume_weighted_actual G nu z Gj (c30rPhysicalSharp_symmetric D Q p s z) gn (stationaryGraphNormalCoord_differentiable G f z iv df hp)
  have zs:∀ᶠ t:ℝ in 𝓝 0,G (normChartLine z (eAxis 0) t)=G z ∧ f (normChartLine z (eAxis 0) t)=f z:=
    Eventually.of_forall (fun t=>⟨(c30rTrueSourceScalarFlow D Q p z hz t s).2,c30rHeightSlopeIsStationary w z t⟩)
  have gt:chartPartial (fun x=>chartVolumeDensity G x*nu x 0) z 0=0:=stationaryGraphTimeFlux_partial_zero G f z Gj gn iv df hp zs
  have atime:chartPartial (fun x=>chartVolumeDensity A x*n x 0) z 0=0:=by
    let F:=fun x=>chartVolumeDensity A x*n x 0
    have dF:DifferentiableAt ℝ F z:=(chartVolume_differentiable A z Aj an).mul (nD 0)
    have eq:F∘normChartLine z (eAxis 0)=ᶠ[𝓝 (0:ℝ)]fun _=>F z:=by
      filter_upwards [vt,zs] with t v₀ gf
      let z':=normChartLine z (eAxis 0) t
      have gr:g z'=g z:=c30rSourceMetricFlow D p z hz t
      have dr:δ z'=δ z:=c30rActiveDFlow D Q p s z hz t
      have lr:L z'=L z:=(c30rTrueSourceScalarFlow D Q p z hz t s).1
      have rr:A z'=A z:=by
        change actualRankMetric (g z') stationTime (v z') (δ z')=actualRankMetric (g z) stationTime (v z) (δ z);rw [gr,v₀,dr]
      have nr:nu z'=nu z:=by
        change stationaryGraphNormalCoord G f z'=stationaryGraphNormalCoord G f z
        unfold stationaryGraphNormalCoord stationaryGraphPressure;rw [gf.1,gf.2]
      change Real.sqrt |(A z').det| *(c30rNativeGaugeLift g z' (c30rSourceLambda s) (L z') (v z') (L z'^(-(1/3):ℝ) • nu z') 0)=
        Real.sqrt |(A z).det| *(c30rNativeGaugeLift g z (c30rSourceLambda s) (L z) (v z) (L z^(-(1/3):ℝ) • nu z) 0)
      rw [rr,lr,v₀,nr]
      unfold c30rNativeGaugeLift
      simp_rw [chartB_eval];rw [gr]
    exact (norm_chart_line_differentiates F (eAxis 0) dF).unique ((hasDerivAt_const (0:ℝ) (F z)).congr_of_eventuallyEq eq)
  have near:=c30rWholeOriginalChamberNear D Q p z hz hf
  have same (i:Ix3):chartPartial (fun x=>chartVolumeDensity A x*n x i.succ) z i.succ=
      chartPartial (fun x=>chartVolumeDensity G x*nu x i.succ) z i.succ:=by
    have oe:(fun x=>chartVolumeDensity A x*n x i.succ)=ᶠ[𝓝 z](fun x=>chartVolumeDensity G x*nu x i.succ):=by
      filter_upwards [near,norm] with x ck h
      exact c30rTrueRankedNormalSpatialCurrent D Q p s hs v f x ck.1 ck.2 h i
    exact DFunLike.congr_fun oe.fderiv_eq _
  change (∑i,chartPartial (fun x=>chartVolumeDensity A x*n x i) z i)=chartVolumeDensity A z*chartVectorDivergence A n z at aw
  change (∑i,chartPartial (fun x=>chartVolumeDensity G x*nu x i) z i)=chartVolumeDensity G z*chartVectorDivergence G nu z at gw
  rw [Fin.sum_univ_succ,atime,zero_add] at aw
  rw [Fin.sum_univ_succ,gt,zero_add] at gw
  simp only [same] at aw
  have ab:=aw.symm.trans gw
  have vr:chartVolumeDensity A z=L z^(1/3:ℝ)*chartVolumeDensity G z:=vol.2
  rw [vr] at ab
  have pos:0<chartVolumeDensity G z:=Real.sqrt_pos.mpr (abs_pos.mpr gn.ne)
  apply (mul_left_cancel₀ (a:=chartVolumeDensity G z) pos.ne')
  calc
    _=(L z^(1/3:ℝ)*chartVolumeDensity G z)*chartVectorDivergence A n z:=by ring
    _=_:=ab

#print axioms c30rOriginalRankDivergenceEqualsSharp
end
end EMClassification.Tod4
