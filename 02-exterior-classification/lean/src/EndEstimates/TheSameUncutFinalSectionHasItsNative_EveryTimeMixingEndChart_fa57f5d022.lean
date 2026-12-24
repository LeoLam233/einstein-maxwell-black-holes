import C30RTod6TheSameTrueSmoothPuncturedFiniteLimitRecoversItsGeometricZeroTraceInItsOwnActualFutureNormalFromItsFullNonstationaryEquation
import C30RSeatSpin.OriginalPhysicalTheSameActualZeroHeightHasItsOrdinaryMaximalGaugeInItsCanonicalRankRoomR4
import C30RTod6TheSameUncutDegenerateEndOfTheLimitingHorizontalSectionHasItsOwnAllAnglePhysicalRegraphAndEveryGenuineScaledHeightPowerR2
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
private theorem uncutNativeGramFromItsTrueNormal
 (G:Cov2)(h:V→ℝ)(x:V)(hs:DifferentiableAt ℝ h x)
 (m:E)(L:E≃L[ℝ]E)(lor:∀u v,chartB G (actualGraphTiltedRepackImmersion h x) u v=graphMinkowskiPair (L u) (L v))
 (unit:chartB G (actualGraphTiltedRepackImmersion h x) m m= -1)
 (orth:∀v,chartB G (actualGraphTiltedRepackImmersion h x) m (fderiv ℝ (actualGraphTiltedRepackImmersion h) x v)=0):
 IsUnit (actualGraphImmersionNativeH G (actualGraphTiltedRepackImmersion h) x).det:=by
 let j:=actualGraphTiltedRepackImmersion h
 let D:=fderiv ℝ j x
 let B:=chartB G (j x)
 let a:=actualGraphImmersionNativeH G j x
 have bs(u v:E):B u v=B v u:=by rw [lor,lor];simp only [graphMinkowskiPair,mul_comm]
 have inj(v:V)(nz:v≠0):D v≠0:=by
   intro bad;apply nz
   have eq:=congrArg (fun u:E=>(actualAxisRepack u).2) bad
   rw [show D v=actualAxisRepack.symm (fderiv ℝ h x v,v) from actualGraph_same_tilted_repack_immersion_true_differential h x v hs] at eq
   simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero,Prod.snd_zero] using eq
 have positive(v:V)(vn:v≠0):0<B (D v) (D v):=by
   rw [lor]
   exact actualGraph_minkowski_orthogonal_to_unit_timelike_positive (L m) (L (D v))
    ((lor m m).symm.trans unit) ((lor m (D v)).symm.trans (orth v))
    (fun zero=>inj v vn (L.injective (zero.trans L.map_zero.symm)))
 have aq(v:Tangent)(vn:v≠0):0<spinPhysicalQuadratic a v:=by
   let w:V:=WithLp.toLp 2 v
   have nz:w≠0:=fun z=>vn (congrArg (fun t:V=>t.ofLp) z)
   have value:=positive w nz
   have expansion:w=∑i:Ix3,v i•endUnitAxis i:=(sum_smul_endUnitAxis w).symm
   rw [expansion] at value
   simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum] at value
   unfold spinPhysicalQuadratic
   convert value using 1
   apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro k hk
   change B (D (endUnitAxis i)) (D (endUnitAxis k))*v i*v k=v i*(v k*B (D (endUnitAxis k)) (D (endUnitAxis i)))
   rw [bs (D (endUnitAxis k)) (D (endUnitAxis i))];ring
 obtain ⟨coef,dp⟩:=actual_spin_coframe_gram_positive a (fun i k=>bs _ _) aq
 change IsUnit a.det;rw [←coef,Matrix.det_mul,Matrix.det_transpose]
 exact (isUnit_iff_ne_zero.mpr dp.ne').mul (isUnit_iff_ne_zero.mpr dp.ne')

/-- The original, uncut horizontal section is maximal for the actual stationary sharp
tensor in its orbit chart. Its normal is exactly the normalized raised conormal of
this height for this tensor, before any rank-gauge change or time-mixing end chart. -/
theorem c30rTod6_the_same_uncut_horizontal_section_has_ordinary_zero_geometric_trace_in_the_actual_stationary_sharp_metric_before_any_rank_or_material_change
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (u:C30RBase H→ℝ)(q:C30RBase H)(subcritical:∀x∈H.outside,c30rOriginalF H x<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let w:=c30rNativeHeight H u q
    let b:=c30rModelCenter H q
    let j:=c30rHeightPoint w
    let z:=j b
    let G:=c30rGSharpFromOriginal D Q q 0
    let N:=stationaryGraphNormalCoord G (c30rHeightSlope w)
    ContMDiff CutModel RModel ∞ u → c30rZeroPhysicalGraphLaw D Q q w →
    ContDiffAt ℝ ∞ j b ∧ ContDiffAt ℝ ∞ N z ∧
    IsUnit (actualGraphImmersionNativeH G j b).det ∧ chartB G z (N z) (N z)= -1 ∧
    chartB G z (N z) (eAxis 0)<0 ∧
    (∀v,chartB G z (N z) (fderiv ℝ j b v)=0) ∧ actualGraphImmersionMaximalGauge G j (N∘j) b=0 ∧
    ∃ W:Set E,IsOpen W ∧ z∈W ∧ (∀i k:Ix4,ContDiffOn ℝ ∞ (fun p=>G p i k) W) ∧
      (∀p∈W,(G p).det<0) ∧ (∀p,(G p).transpose=G p):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro w b j z G N uS law
  let e:=extChartAt CutModel q
  let f:=c30rHeightSlope w
  let r:=c30rSourceRoom D q
  let P:=stationaryGraphPressure G f
  have s : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have f0 (x : SpaceTimeModel) : c30rOriginalF H (r x)<1 :=
    subcritical _ (D.product ((actualAxisRepack x).1,e.symm (actualAxisRepack x).2)).property
  have bI : b∈e.target := e.map_source (mem_extChartAt_source q)
  have zI : c30rInsideSource H q z := by
    change (actualAxisRepack (j b)).2∈e.target
    rw [c30rHeightPoint_spatial]
    exact bI
  have P0 : 0<P z := law.2.2.2.1
  have wSmooth (y : SpaceModel) (hy : y∈e.target) : ContDiffAt ℝ ∞ w y := by
    have ei : ContMDiffAt CutModel CutModel ∞ e.symm y :=
      (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (uS.contMDiffAt.comp y ei)
  have jj (y : SpaceModel) (hy : y∈e.target) : ContDiffAt ℝ ∞ j y :=
    actualAxisRepack.symm.contDiff.contDiffAt.comp y ((wSmooth y hy).prodMk contDiffAt_id)
  have gSm(x:E)(hi:c30rInsideSource H q x):ContDiffAt ℝ ∞ G x:=
    (c30rGenuineSharpMetricAndPricesSmooth D Q q 0 s x hi (f0 x)).1
  have fSm(x:E)(hi:c30rInsideSource H q x):ContDiffAt ℝ ∞ f x:=
    c30rReadSpatialDerivative.contDiff.contDiffAt.comp x
       (((wSmooth _ hi).fderiv_right (m:=∞) (by simp)).comp x c30rSpatialProjection.contDiff.contDiffAt)
  have sy(p:E):(G p).transpose=G p:=c30rPhysicalSharp_symmetric D Q q 0 p
  have gJ:MetricJetAt G z:=fun i k=>differentiableAt_pi.mp
    (differentiableAt_pi.mp ((gSm z zI).differentiableAt (by simp)) i) k
  have po:∀ᶠ p in 𝓝 z,0<P p:=(c30rTrueSharpGraphPressureContinuousAt G f z gJ
    ((fSm z zI).differentiableAt (by simp)) P0).eventually (Ioi_mem_nhds P0)
  obtain ⟨W,keep,opened,atZ⟩:=_root_.eventually_nhds_iff.mp (((c30rInsideSourceOpen H q).eventually_mem zI).and po)
  have gc(i k:Ix4):ContDiffOn ℝ ∞ (fun p=>G p i k) W:=fun p hp=>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (gSm p (keep p hp).1) i) k).contDiffWithinAt
  have gd(p:E)(hp:p∈W):(G p).det<0:=
    c30rTrueSharpChartNegativeDet D Q q 0 s f p (keep p hp).1 (f0 p) (keep p hp).2
  have conn:MetricConnectionAt G z:=
    actual_genericChartMetricConnectionAt G W opened gc
      (fun p i k=>congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A k i) (sy p)) (fun p hp=>(gd p hp).ne) z atZ
  have coord(i:Ix4):ContDiffAt ℝ ∞ (fun p=>N p i) z:=by
    change ContDiffAt ℝ ∞ (fun p=>stationaryGraphNormalCoord G f p i) z
    rw [c30rNormalDatumReadsActual]
    exact (c30rNormalDataSmooth i (c30rMetricSlope G f z) (c30rPositiveGraphHasMetricUnit G f z P0) P0).comp z
      (ContDiffAt.prodMk (f:=G) (g:=f) (gSm z zI) (fSm z zI))
  have ns:ContDiffAt ℝ ∞ N z:=by
    have eq:N=(fun p:E=>∑i:Ix4,N p i • eAxis i):=funext (fun p=>(sum_smul_eAxis (N p)).symm)
    rw [eq];exact ContDiffAt.sum (fun i _=>(coord i).smul contDiffAt_const)
  have ambient:∀ᶠ p in 𝓝 z,chartB G p (N p) (N p)= -1:=by
    filter_upwards [opened.eventually_mem atZ] with p hp
    exact actualGraph_written_same_physical_normal_is_unit G f p (sy p)
      (isUnit_iff_ne_zero.mpr (gd p hp).ne) (by rw [Matrix.transpose_nonsing_inv,sy]) (keep p hp).2
  have slopes:actualGraphVerticalPhysicalSlope w=f:=by
    funext p i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w ((actualAxisRepack p).2) i
  have frame(y:V)(hy:y∈e.target)(ok:j y∈W):
      chartB G (j y) (N (j y)) (eAxis 0)<0 ∧
      ∀v,chartB G (j y) (N (j y)) (fderiv ℝ j y v)=0:=by
    have p0:0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (j y):=slopes.symm ▸ (keep (j y) ok).2
    have h:=(EMClassification.Tod4.c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
      G w y ((wSmooth y hy).differentiableAt (by simp)) (sy (j y)) (isUnit_iff_ne_zero.mpr (gd (j y) ok).ne) p0).2
    rw [slopes] at h;exact h
  have ortho:= (frame b bI atZ).2
  have near:∀ᶠ y in 𝓝 b,∀v,chartB G (j y) (N (j y)) (fderiv ℝ j y v)=0:=by
    filter_upwards [(isOpen_extChartAt_target q).eventually_mem bI,(jj b bI).continuousAt.tendsto.eventually (opened.eventually_mem atZ)] with y hy wy
    exact (frame y hy wy).2
  obtain ⟨L,eqL⟩:=c30rGlobalSharpNativeLorentzFrame Q 0 s (r z) (f0 z)
  let D₀:=mfderiv STModel STModel r z
  let J:E→L[ℝ]E:=L.toContinuousLinearMap.comp D₀
  have value(a c:E):chartB G z a c=graphMinkowskiPair (J a) (J c):=
    (c30rTrueSharpChartAllTangentRead D Q q 0 z zI a c).trans (eqL _ _)
  have inj:Injective J:=by
    intro a c ac;apply horizon_chartB_injective_of_det G z (isUnit_iff_ne_zero.mpr (gd z atZ).ne)
    ext v;rw [value,value,ac]
  let J₀:E≃L[ℝ]E:=(LinearEquiv.ofBijective J.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have gram:=uncutNativeGramFromItsTrueNormal G w b ((wSmooth b bI).differentiableAt (by simp)) (N z) J₀ value ambient.self_of_nhds ortho
  have join:=actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge
    G j N b conn ((jj b bI).of_le (by simp)) (ns.differentiableAt (by simp)) ambient near gram
  exact ⟨jj b bI,ns,gram,ambient.self_of_nhds,(frame b bI atZ).1,ortho,join.symm.trans law.1,
    W,opened,atZ,gc,gd,sy⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_uncut_horizontal_section_has_ordinary_zero_geometric_trace_in_the_actual_stationary_sharp_metric_before_any_rank_or_material_change
