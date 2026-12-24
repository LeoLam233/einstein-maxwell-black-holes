import C30RTod6TheSameUncutFinalSectionHasItsNativeMeanCurvatureInTheActualPhysicalSharpMetricBeforeEveryTimeMixingEndChart
import C30RTod6TheActualFiniteMaterialEventAndTheSameRetainedNativeTensorProduceOneTwoWaySpacetimeIsometryWithTheirOwnClockAndIdenticalPositiveGraph
import C30RTod6AnActualRecedingCompactResidualSuppliesItsEntireGeometricMaximalEquationAndCanonicalFutureNormalDirectlyAfterTheGenuineLocalTimeMixingAndUnitChange
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci Tod3.RestHarmonic Tod3.StationaryTransform Tod3.Recovery TopologicalSpace
open scoped Topology ContDiff BigOperators Manifold Matrix BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
private theorem truePositiveWindowConstantUnit6 (B:Cov2)(a:ℝ)(x u v:E):
 chartB (fun z=>a • B z) x u v=a*chartB B x u v:=by
 simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _;ring
private theorem uncutPhysicalPositiveUnitsGram6 (G:Cov2)(j:V→E)(r:ℝ)(a:V):
 actualGraphImmersionNativeH (fun w=>r • G w) j a=r • actualGraphImmersionNativeH G j a:=by
 ext i k
 let vi:=fderiv ℝ j a (endUnitAxis i)
 let vk:=fderiv ℝ j a (endUnitAxis k)
 change chartB (fun z=>r • G z) (j a) vi vk=r * chartB G (j a) vi vk
 simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring


private theorem transferUncutSectionIntoThisPhysicalEnd6
 (G B:Cov2)(F:E→E)(R:V→V)(j N:V→E)(w:V→ℝ)(x:V)
 (O U:Set E)(Oo:IsOpen O)(Uo:IsOpen U)(rs:ContDiffAt ℝ 2 R x)(js:ContDiffAt ℝ 2 j (R x))(ws:DifferentiableAt ℝ w x)
 (gc:∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) O)(bc:∀i k,ContDiffOn ℝ ∞ (fun z=>B z i k) U)
 (gd:∀z∈O,(G z).det≠0)(bd:∀z∈U,(B z).det≠0)(gy:∀z∈O,(G z).transpose=G z)(byr:∀z∈U,(B z).transpose=B z):
 let a:=R x;let z:=j a
 let jr:=actualGraphTiltedRepackImmersion w
 let y:=jr x
 let P:=actualGraphVerticalPhysicalSlope w
 let m:=fun v=>stationaryGraphNormalCoord B P (jr v)
 z∈O→y∈U→WrittenIsometryAt G B F z→jr=ᶠ[𝓝 x](F∘(j∘R))→
 IsUnit (actualGraphImmersionNativeH G j a).det→
 chartB G z (N a) (N a)= -1→(∀v,chartB G z (N a) (fderiv ℝ j a v)=0)→
 actualGraphImmersionMaximalGauge G j N a=0→
 (∃L:E≃L[ℝ]E,∀v u,chartB B y v u=graphMinkowskiPair (L v) (L u))→
 chartB B y (eAxis 0) (eAxis 0)<0→
 0<stationaryGraphPressure B P y ∧ chartB B y (m x) (m x)= -1 ∧
 (∀v,chartB B y (m x) (fderiv ℝ jr x v)=0) ∧ actualGraphImmersionMaximalGauge B jr m x=0:=by
 intro a z jr y P m zo yu isom same gram unit orth zero screen time
 let D:=fderiv ℝ R x
 let T:=fderiv ℝ F z
 let b:=T (N a)
 have pt:y=F z:=same.self_of_nhds
 have df:DifferentiableAt ℝ F z:=isom.smooth.differentiableAt (by norm_num)
 have dv:DifferentiableAt ℝ j a:=js.differentiableAt (by norm_num)
 have dr:DifferentiableAt ℝ R x:=rs.differentiableAt (by norm_num)
 have dj:∀v:V,fderiv ℝ jr x v=T (fderiv ℝ j a (D v)):=by
   have c : fderiv ℝ jr x=fderiv ℝ (F∘(j∘R)) x := same.fderiv_eq
   rw [fderiv_comp x df (dv.comp x dr),fderiv_comp x dv dr] at c
   exact fun v=>congrArg (fun A:V→L[ℝ]E=>A v) c
 have inj:Function.Injective D:=by
   intro u v uv
   have eqr:fderiv ℝ jr x u=fderiv ℝ jr x v:=by rw [dj,dj,uv]
   rw [show fderiv ℝ jr x u=actualAxisRepack.symm (fderiv ℝ w x u,u) from actualGraph_same_tilted_repack_immersion_true_differential w x u ws,
     show fderiv ℝ jr x v=actualAxisRepack.symm (fderiv ℝ w x v,v) from actualGraph_same_tilted_repack_immersion_true_differential w x v ws] at eqr
   exact congrArg Prod.snd (actualAxisRepack.symm.injective eqr)
 let K:V≃ₗ[ℝ]V:=LinearEquiv.ofBijective D.toLinearMap ⟨inj,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj⟩
 have rk:(actualSpatialJacobian R x).det≠0:=by
   rw [actualSpatialJacobian,actual_spatial_transfer_det]
   exact K.isUnit_det'.ne_zero
 have bu:chartB B y b b= -1:=by rw [pt];exact (isom.pair _ _).trans unit
 have bo(v:V):chartB B y b (fderiv ℝ jr x v)=0:=by
   rw [pt,dj];exact (isom.pair _ _).trans (orth _)
 obtain ⟨J,jj⟩:=screen
 have timeNe:(eAxis 0:E)≠0:=by intro bad;simpa only [bad,map_zero,ContinuousLinearMap.zero_apply,lt_self_iff_false] using time
 have nz:chartB B y b (eAxis 0)≠0:=by
   intro bad
   have pos:=actualGraph_minkowski_orthogonal_to_unit_timelike_positive (J b) (J (eAxis 0))
     ((jj b b).symm.trans bu) ((jj b (eAxis 0)).symm.trans bad)
     (fun eq=>timeNe (J.injective (eq.trans J.map_zero.symm)))
   rw [←jj] at pos
   exact (not_lt_of_ge pos.le) time
 obtain ⟨sg,ss,st⟩:∃c:ℝ,c*c=1 ∧ chartB B y (c • b) (eAxis 0)<0:=by
   by_cases h:chartB B y b (eAxis 0)<0
   · exact ⟨1,by norm_num,by simpa using h⟩
   · refine ⟨-1,by norm_num,?_⟩
     have hp:0<chartB B y b (eAxis 0):=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm nz)
     simpa only [neg_smul,one_smul,map_neg,ContinuousLinearMap.neg_apply,neg_lt_zero] using hp
 have u':chartB B y (sg • b) (sg • b)= -1:=by
   simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,bu,←mul_assoc,ss,one_mul]
 have o'(v:V):chartB B y (sg • b) (fderiv ℝ jr x v)=0:=by
   simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,bo v,mul_zero]
 obtain ⟨press,normal,_⟩:=c30rTod5_the_true_unit_normal_on_the_actual_regraph_determines_its_regular_pressure_and_normal_literally
   B w x ws (sg • b) (byr y yu) (isUnit_iff_ne_zero.mpr (bd y yu)) u' o' (neg_pos.mpr st)
 let pushed:V→E:=fun v=>fderiv ℝ F (j (R v)) (N (R v))
 have near:∀ᶠ v in 𝓝 x,DifferentiableAt ℝ R v ∧ DifferentiableAt ℝ j (R v) ∧ DifferentiableAt ℝ F (j (R v)):=by
   have rr:=((rs.of_le (by norm_num):ContDiffAt ℝ 1 R x).eventually (by norm_num))
   have js':=dr.continuousAt.tendsto.eventually (((js.of_le (by norm_num):ContDiffAt ℝ 1 j a).eventually (by norm_num)))
   have fsnear:∀ᶠ v in 𝓝 x, ContDiffAt ℝ 1 F (j (R v)):=
     (dv.continuousAt.comp dr.continuousAt).tendsto.eventually ((isom.smooth.of_le (by norm_num):ContDiffAt ℝ 1 F z).eventually (by norm_num))
   filter_upwards [rr,js',fsnear] with v vr vj vf
   exact ⟨vr.differentiableAt (by norm_num),vj.differentiableAt (by norm_num),vf.differentiableAt one_ne_zero⟩
 have g:=c30rTod5_the_true_time_mixing_ambient_regraph_transports_the_same_original_maximal_gauge G B F R j N jr pushed x O U Oo Uo zo (pt ▸ yu) gc bc gd bd gy byr
   isom js rs near orth gram.ne_zero rk same rfl
 have nm:m x=sg • pushed x:=normal
 have nrm:m x=sg • b:=normal
 have pm:0<stationaryGraphPressure B P y:=by rw [press];exact sq_pos_of_pos (inv_pos.mpr (neg_pos.mpr st))
 have pg:=c30rTod5_the_actual_native_shape_trace_reads_only_the_same_pointwise_normal_coefficient B jr pushed m x sg nm
 exact ⟨pm,nrm.symm ▸ u',fun v=>nrm.symm ▸ o' v,by rw [pg,g,zero,mul_zero]⟩

/-- No compact filling is used here: the true product gives the inverse of the
material four-chart, and equality of the original stationary height gives the
same graph in those charts. The actual uncut equation then determines the
future unit normal and zero mean curvature of this very material roof. -/
theorem c30rTod6_the_same_original_uncut_zero_graph_has_its_own_future_normal_and_zero_geometric_trace_in_every_real_time_mixing_end_chart_in_positive_units
    {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (u:C30RBase H→ℝ)(gap:∀y∈H.outside,c30rOriginalF H y<1)(β:ℝ)(βp:0<β)
    (X:E→M)(B:Cov2)(U:Opens E)(time:E→ℝ)(q:E→C30RBase H)(w:V→ℝ)(x:V):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let jr:=actualGraphTiltedRepackImmersion w
    let y:=jr x
    let P:=actualGraphVerticalPhysicalSlope w
    let m:=stationaryGraphNormalCoord B P∘jr
    ContMDiff CutModel RModel ∞ u → (∀p,c30rZeroPhysicalGraphLaw N Qe p (c30rNativeHeight H u p)) →
    y∈U → ContDiffAt ℝ 2 w x →
    (∀z∈U,X z=(N.product (time z,q z)).val ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt STModel CutModel ∞ q z) →
    (∀z∈U,B z=β^2 • restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0) z) →
    (∀i k,ContDiffOn ℝ ∞ (fun z=>B z i k) U) → (∀z∈U,(B z).det≠0) → (∀z∈U,(B z).transpose=B z) →
    (∃L:E≃L[ℝ]E,∀v a,chartB B y v a=graphMinkowskiPair (L v) (L a)) →
    chartB B y (eAxis 0) (eAxis 0)<0 → (∀ᶠ v in 𝓝 x,time (jr v)=u (q (jr v))) →
    0<stationaryGraphPressure B P y ∧ chartB B y (m x) (m x)= -1 ∧ chartB B y (m x) (eAxis 0)<0 ∧
      (∀v,chartB B y (m x) (fderiv ℝ jr x v)=0) ∧ actualGraphImmersionMaximalGauge B jr m x=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro jr y P m us law yu ws coords realB bs bd sy lor future roof
  let p:=q y
  let a:=extChartAt CutModel p
  let χ:=fun z:E=>actualAxisRepack.symm (time z,a (q z))
  let r:=c30rSourceRoom N p
  let G:=c30rGSharpFromOriginal N Qe p 0
  let G':=fun z=>β^2 • G z
  let h:=c30rNativeHeight H u p
  let j:=c30rHeightPoint h
  let n:=stationaryGraphNormalCoord G (c30rHeightSlope h)∘j
  let R:=fun v:V=>a (q (jr v))
  have center:R x=c30rModelCenter H p:=rfl
  have self:p∈a.source:=mem_extChartAt_source p
  have around:{z:E|z∈U ∧ q z∈a.source}∈𝓝 y:=(U.isOpen.eventually_mem yu).and
    ((coords y yu).2.2.continuousAt ((isOpen_extChartAt_source p).mem_nhds self))
  obtain ⟨small,sub,op,yS⟩:=_root_.mem_nhds_iff.mp around
  let O:Opens E:=⟨small,op⟩
  have here(z:E)(oz:z∈O):z∈U:=(sub oz).1
  have within(z:E)(oz:z∈O):q z∈a.source:=(sub oz).2
  have rep(z:E):actualAxisRepack (χ z)=(time z,a (q z)):=actualAxisRepack.apply_symm_apply _
  have ins(z:E)(oz:z∈O):c30rInsideSource H p (χ z):=by
    change (actualAxisRepack (χ z)).2∈a.target;rw [rep];exact a.map_source (within z oz)
  have event(z:E)(oz:z∈O):X z=r (χ z):=by
    rw [(coords z (here z oz)).1]
    change (N.product (time z,q z)).val=(N.product ((actualAxisRepack (χ z)).1,a.symm (actualAxisRepack (χ z)).2)).val
    rw [rep,a.left_inv (within z oz)]
  have spatial(z:E)(oz:z∈O):ContDiffAt ℝ ∞ (a∘q) z:=by
    have chart:ContMDiffAt CutModel 𝓘(ℝ,V) ∞ a (q z):=
      contMDiffAt_extChartAt' (by simpa only [a,extChartAt_source] using within z oz)
    exact contMDiffAt_iff_contDiffAt.mp (chart.comp z (coords z (here z oz)).2.2)
  have smooth(z:E)(oz:z∈O):ContDiffAt ℝ ∞ χ z:=
    actualAxisRepack.symm.contDiff.contDiffAt.comp z ((coords z (here z oz)).2.1.prodMk (spatial z oz))
  have pair(z:E)(oz:z∈O)(v t:E):chartB G' (χ z) (fderiv ℝ χ z v) (fderiv ℝ χ z t)=chartB B z v t:=by
    have germ:X=ᶠ[𝓝 z]r∘χ:=(O.isOpen.eventually_mem oz).mono (fun k hk=>event k hk)
    have dr:=((c30rSourceRoomSmooth N p (χ z) (ins z oz)).mdifferentiableAt (by simp)).hasMFDerivAt
    have dc:=((smooth z oz).differentiableAt (by simp)).hasFDerivAt
    have deriv:mfderiv NativeSpaceTimeModel STModel X z=(mfderiv NativeSpaceTimeModel STModel r (χ z)).comp (fderiv ℝ χ z):=
      ((dr.comp z dc.hasMFDerivAt).congr_of_eventuallyEq germ).mfderiv
    let B₀:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0)
    have physical:chartB B z v t=chartB (fun k=>β^2 • B₀ k) z v t:=by
      simp only [chartB_eval,realB z (here z oz),B₀]
    rw [physical,truePositiveWindowConstantUnit6,truePositiveWindowConstantUnit6,
      c30rTrueSharpChartAllTangentRead N Qe p 0 (χ z) (ins z oz),
      actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings,deriv,event z oz]
    rfl
  obtain ⟨e,yE,eS,mapE,_,reverse⟩:=
    c30rTod6_the_true_metric_germ_of_a_same_event_four_dimensional_end_reread_produces_its_own_smooth_inverse_and_both_written_isometries
      B G' O χ y yS smooth (fun z oz=>isUnit_iff_ne_zero.mpr (bd z (here z oz))) pair
  have jrc:ContDiffAt ℝ 2 jr x:=actualAxisRepack.symm.contDiff.contDiffAt.comp x (ws.prodMk contDiffAt_id)
  have rs:ContDiffAt ℝ 2 R x:=by
    have sp : ContDiffAt ℝ 2 (a ∘ q) (jr x) := (spatial y yS).of_le (by simp)
    exact sp.comp x jrc
  have reread:jr=ᶠ[𝓝 x]e.symm∘(j∘R):=by
    filter_upwards [jrc.continuousAt.tendsto.eventually (e.open_source.eventually_mem yE),roof] with v he hv
    have aq:=within (jr v) (eS he)
    have written:j (R v)=e (jr v):=by
      rw [mapE]
      change actualAxisRepack.symm (u (a.symm (a (q (jr v)))),a (q (jr v)))=actualAxisRepack.symm (time (jr v),a (q (jr v)))
      rw [a.left_inv aq,hv]
    change jr v=e.symm (j (R v));rw [written,e.left_inv he]
  have jy:j (R x)=e y:=by
    have ec:=e.left_inv yE
    have aq:=within y (eS yE)
    rw [mapE]
    change actualAxisRepack.symm (u (a.symm (a (q y))),a (q y))=actualAxisRepack.symm (time y,a (q y))
    rw [a.left_inv aq,roof.self_of_nhds]
  have rev:WrittenIsometryAt G' B e.symm (j (R x)):=jy.symm ▸ (reverse _ (e.map_source yE)).2
  obtain ⟨js,_,gg,unit,_,orth,zero,W,wop,zW,gc,gd,gs⟩:=
    c30rTod6_the_same_uncut_horizontal_section_has_ordinary_zero_geometric_trace_in_the_actual_stationary_sharp_metric_before_any_rank_or_material_change N Qe u p gap us (law p)
  let z:=j (R x)
  have wZ:z∈W:=zW
  have gj:MetricJetAt G z:=fun i k=>((gc i k).contDiffAt (wop.mem_nhds wZ)).differentiableAt (by simp)
  let n':=fun v=>β⁻¹ • n v
  have gdet:IsUnit (actualGraphImmersionNativeH G j (R x)).det:=gg
  have scale:=c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal G j n (R x) β βp (isUnit_iff_ne_zero.mpr (gd z wZ).ne) gj gdet
  have un:chartB G' z (n' (R x)) (n' (R x))= -1:=scale.1.trans unit
  have ort(v:V):chartB G' z (n' (R x)) (fderiv ℝ j (R x) v)=0:=by
    have o:chartB G z (n (R x)) (fderiv ℝ j (R x) v)=0:=orth v
    rw [scale.2.1 v,o,mul_zero]
  have mean:actualGraphImmersionMaximalGauge G' j n' (R x)=0:=by
    have c:actualGraphImmersionMaximalGauge G j n (R x)=0:=zero
    simpa only [G',n',c,mul_zero] using scale.2.2
  have gr:IsUnit (actualGraphImmersionNativeH G' j (R x)).det:=by
    rw [show actualGraphImmersionNativeH G' j (R x)=β^2 • actualGraphImmersionNativeH G j (R x) from uncutPhysicalPositiveUnitsGram6 G j _ _,Matrix.det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ βp.ne')) gdet.ne_zero)
  have ac(i k:Ix4):ContDiffOn ℝ ∞ (fun t=>G' t i k) W:=contDiffOn_const.mul (gc i k)
  have ad(v:E)(hv:v∈W):(G' v).det≠0:=by change (β^2 • G v).det≠0;rw [Matrix.det_smul];exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ βp.ne')) (gd v hv).ne
  have ay(v:E)(_hv:v∈W):(G' v).transpose=G' v:=by change (β^2 • G v).transpose=β^2 • G v;rw [Matrix.transpose_smul,gs]
  obtain ⟨pp,uu,oo,mm⟩:=transferUncutSectionIntoThisPhysicalEnd6 G' B e.symm R j n' w x W U wop U.isOpen rs (js.of_le (by simp)) (ws.differentiableAt (by norm_num)) ac bs ad bd ay sy wZ yu rev reread gr un ort mean lor future
  have fut:=(c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph B w x (ws.differentiableAt (by norm_num)) (sy y yu) (isUnit_iff_ne_zero.mpr (bd y yu)) pp).2.1
  exact ⟨pp,uu,fut,oo,mm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_uncut_zero_graph_has_its_own_future_normal_and_zero_geometric_trace_in_every_real_time_mixing_end_chart_in_positive_units
