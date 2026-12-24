import C30RSeatHorizontalGraphGaugeJets
import C30RSeatHorizontalMeasuredCurvature
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- The graph equation on the section implies the equation throughout
the four-dimensional stationary tube: both the slope and every source
metric first derivative are translated, rather than extrapolating a
scalar equality at the central point. -/
theorem c30rTrueSharpDivergenceTravelsWithActualClock (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (x:SpaceTimeModel) (t:ℝ)
    (i:c30rInsideSource H p x) (hf:c30rOriginalF H (c30rSourceRoom D p x)<1) (dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection x))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) x):
    let G:=c30rGSharpFromOriginal D Q p s
    let n:=stationaryGraphNormalCoord G (c30rHeightSlope w)
    chartVectorDivergence G n (x+t • eAxis 0)=chartVectorDivergence G n x := by
  intro G n
  let f:=c30rHeightSlope w
  let J:=c30rMetricSlope G f
  have dG: DifferentiableAt ℝ G x:=(c30rRealParameterFderivFormula D Q p x i hf s hs).1
  have ds: DifferentiableAt ℝ f x:=(c30rPhysicalHeightHessianJet w x dd).1
  have dj:DifferentiableAt ℝ J x:=dG.prodMk ds
  have st:(fun y=>J (y+t • eAxis 0))=ᶠ[𝓝 x]J:=by
    filter_upwards [(c30rInsideSourceOpen H p).mem_nhds i] with y hy
    exact Prod.ext (c30rTrueSourceScalarFlow D Q p y hy t s).2 (c30rHeightSlopeIsStationary w y t)
  have d:=c30rStationaryTransportJet J x (t • eAxis 0) dj st
  have val:J (x+t • eAxis 0)=J x:=st.self_of_nhds
  have pr:0<stationaryGraphPressure G f (x+t • eAxis 0):=by
    change 0<c30rPRead (J (x+t • eAxis 0)).1⁻¹ (J (x+t • eAxis 0)).2;rw [val];exact hp
  rw [c30rWrittenDivergenceIsTrue G f (x+t • eAxis 0) pr d.1,c30rWrittenDivergenceIsTrue G f x hp dj]
  change c30rGraphDivergenceData (J (x+t • eAxis 0)) (fun a=>fderiv ℝ J (x+t • eAxis 0) (eAxis a))=_
  rw [val]
  exact congrArg (c30rGraphDivergenceData (J x)) (funext (fun a=>DFunLike.congr_fun d.2 (eAxis a)))

theorem c30rStationaryReadOfPhysicalGaugeHoldsOnTheTube {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4)
    (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom) (F:SpaceTimeModel→SpaceTimeModel) (z:SpaceTimeModel)
    (fs:ContDiffAt ℝ 2 F z) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0) (dom:∀ᶠ y in 𝓝 z,F y∈W.dom):
    ∀ᶠ y in 𝓝 z,∀ᶠ t:ℝ in 𝓝 0,c30rReadOne F l (normChartLine y (eAxis 0) t)=c30rReadOne F l y := by
  have df:∀ᶠ y in 𝓝 z,DifferentiableAt ℝ F y:=(fs.eventually (by norm_num)).mono (fun _ a=>a.differentiableAt (by norm_num))
  filter_upwards [df,dom,eventually_eventually_nhds.mpr df,eventually_eventually_nhds.mpr dom] with y dy iy dy' iy'
  have line:HasDerivAt (fun t:ℝ=>y+t • eAxis 0) (eAxis 0) 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add y
  have mo:Tendsto (fun t:ℝ=>y+t • eAxis 0) (𝓝 0) (𝓝 y):=by simpa only [zero_smul,add_zero] using line.continuousAt.tendsto
  filter_upwards [mo.eventually dy',mo.eventually iy'] with t d near
  have jet:=c30rTimeAffineJet F time y t dy d
  have vv:l (F (y+t • eAxis 0))=l (F y):=by rw [time];ext i;exact st i t _ iy (time y t ▸ near)
  funext i;change c30rGaugeOne (l (F (y+t • eAxis 0))) (fderiv ℝ F (y+t • eAxis 0) (eAxis i))=c30rGaugeOne (l (F y)) (fderiv ℝ F y (eAxis i))
  rw [vv,jet]

theorem c30rRealMaximalSectionPaysAnAmbientDivergenceGerm
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1)
    (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 3 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    (max:∀ᶠ a in 𝓝 b,c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w a)
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (good:W.c30rPrimitive Q s l) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs:ContDiffAt ℝ ∞ F (c30rHeightPoint w b)) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    let v:=c30rReadOne F l
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    chartVectorDivergence A n=ᶠ[𝓝 (c30rHeightPoint w b)]fun _=>(0:ℝ) := by
  intro v A n
  let z:=c30rHeightPoint w b
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  have spa:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have pmo:Tendsto c30rSpatialProjection (𝓝 z) (𝓝 b):=by rw [←spa];exact c30rSpatialProjection.continuous.continuousAt
  have nearC:∀ᶠ a in 𝓝 b,ContDiffAt ℝ 2 w a:=(wd.of_le (m:=2) (by norm_num)).eventually (by norm_num)
  have hsd(a:SpaceModel)(a2:ContDiffAt ℝ 2 w a):DifferentiableAt ℝ (fderiv ℝ w) a:=(a2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=spa.symm ▸ hsd b (wd.of_le (by norm_num))
  have g:DifferentiableAt ℝ G z:=(c30rRealParameterFderivFormula D Q p z hz hf s hs).1
  have gd:MetricJetAt G z:=fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp g i) j
  have fd:DifferentiableAt ℝ f z:=(c30rPhysicalHeightHessianJet w z dd).1
  have pos:∀ᶠ x in 𝓝 z,0<stationaryGraphPressure G f x:=(c30rTrueSharpGraphPressureContinuousAt G f z gd fd hp).eventually (Ioi_mem_nhds hp)
  obtain ⟨norm,_,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have f2:∀ᶠ x in 𝓝 z,ContDiffAt ℝ 2 F x:=(fs.of_le (m:=2) (by norm_num)).eventually (by norm_num)
  have vs:=c30rStationaryReadOfPhysicalGaugeHoldsOnTheTube W l st F z (fs.of_le (by norm_num)) time (phys.mono (fun _ a=>a.1))
  filter_upwards [pmo.eventually nearC,pmo.eventually max,c30rWholeOriginalChamberNear D Q p z hz hf,pos,
    eventually_eventually_nhds.mpr norm, f2, phys,vs] with x cx eq ch px nx fx rx sx
  let a:=c30rSpatialProjection x
  let t:=w a-(actualAxisRepack x).1
  have hit:x+t • eAxis 0=c30rHeightPoint w a:=by
    apply actualAxisRepack.injective;rw [actual_axisRepack_translate];apply Prod.ext
    · change (actualAxisRepack x).1+t=w a;dsimp only [t];ring
    · change (actualAxisRepack x).2=(actualAxisRepack (actualAxisRepack.symm (w a,a))).2;rw [ContinuousLinearEquiv.apply_symm_apply];rfl
  have dx:=hsd a cx
  have pr:=c30rTrueSharpDivergenceTravelsWithActualClock D Q p s hs w x t ch.1 ch.2 dx px
  change chartVectorDivergence G (stationaryGraphNormalCoord G f) (x+t • eAxis 0)=_ at pr
  rw [hit] at pr
  have vd(i:Ix4):DifferentiableAt ℝ (fun y=>v y i) x:=c30rChartPullOneIsDifferentiable F l x fx
    (fun j=>((good.1 j).contDiffAt (W.dom_open.mem_nhds rx.1)).differentiableAt (by simp)) i
  have native:=c30rOriginalRankDivergenceEqualsSharp D Q p s hs w x ch.1 ch.2 dx px v nx vd sx
  change c30rSourceL D Q p s x^(1/3:ℝ)*chartVectorDivergence A n x=chartVectorDivergence G (stationaryGraphNormalCoord G f) x at native
  rw [←pr,show chartVectorDivergence G (stationaryGraphNormalCoord G f) (c30rHeightPoint w a)=0 from eq] at native
  exact (mul_eq_zero.mp native).resolve_left (Real.rpow_pos_of_pos (c30rTrueGlobalLPositive Q s hs _ ch.2) _).ne'

#print axioms c30rRealMaximalSectionPaysAnAmbientDivergenceGerm
end
end EMClassification.Tod4


