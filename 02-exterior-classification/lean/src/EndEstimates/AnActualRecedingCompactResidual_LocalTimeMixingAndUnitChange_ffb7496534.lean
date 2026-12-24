import C30RTod6EveryGenuineCompactStationaryADMFillingProducesItsOwnUncutGeometricMaximalNormalBeforeAnyTimeMixingPhysicalReread
import C30RTod6TheNonlinearRegularRegraphOfTheOneTruePuncturedMaximalSectionInheritsItsOwnFutureZeroTraceWithoutAssumingAnInverseRulerOrTheSignOfItsNormal
import C30RTod6TheRegularPositiveHalfOfTheGenuinePuncturedSharpComparisonLimitPaysItsOwnGeometricMaximalGaugeDirectlyFromItsOriginalFullScaledEquationAtEveryPhysicalCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci Tod3.RestHarmonic Tod3.StationaryTransform TopologicalSpace
open scoped Topology ContDiff BigOperators Manifold Matrix BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

private theorem physicalNativePositiveRescaleGram6 (G:Cov2)(j:V→E)(r:ℝ)(a:V):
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


private theorem localRegraphAtTheActualNativeIsometry6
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
/-- An actual native compact zero in its own chart pays every invariant of its
time-mixed physical graph: the observer is its own normalized conormal and the
second fundamental trace is zero in the new metric. Only the true local
isometry is used; neither a globally smooth chart extension nor an inverse
coordinate derivative is an input. A constant change of physical units is allowed. -/
theorem c30rTod6_the_genuine_compact_ADM_residual_supplies_its_regular_future_normal_and_zero_geometric_trace_after_its_actual_local_time_mixing_reread_in_any_positive_metric_units
 {T:Type*}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(p:T)(u:T→ᵇℝ)
 (C:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
 (P:D.pressureAdmissible s u)(Z:actualFillingCompactADMPhysicalResidual A D s u=0)
 (O:Opens V)(inside:(O:Set V)⊆(A.chart p).target)
 (lor:∀y∈O,∃L:E≃L[ℝ]E,∀v w,chartB (D.metricAt s p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
 (B:Cov2)(U:Opens E)(bc:∀i k,ContDiffOn ℝ ∞ (fun z=>B z i k) U)(bd:∀z∈U,(B z).det≠0)
 (byr:∀z∈U,(B z).transpose=B z)(F:E→E)(R:V→V)(w:V→ℝ)(β:ℝ)(βpos:0<β)(x:V)
 (rs:ContDiffAt ℝ 2 R x)(ws:DifferentiableAt ℝ w x)(ox:R x∈O):
 let G:=D.metricAt s p
 let h:V→ℝ:=u∘(A.chart p).symm
 let j:=actualGraphTiltedRepackImmersion h
 let k:=actualGraphTiltedRepackImmersion w
 let Q:=actualGraphVerticalPhysicalSlope w
 let n:=stationaryGraphNormalCoord B Q∘k
 k x∈U→WrittenIsometryAt (fun z=>β^2 • G z) B F (j (R x))→
 k=ᶠ[𝓝 x](F∘(j∘R))→
 (∃L:E≃L[ℝ]E,∀v w,chartB B (k x) v w=graphMinkowskiPair (L v) (L w))→
 chartB B (k x) (eAxis 0) (eAxis 0)<0→
 0<stationaryGraphPressure B Q (k x) ∧ chartB B (k x) (n x) (n x)= -1 ∧
 chartB B (k x) (n x) (eAxis 0)<0 ∧
 (∀v,chartB B (k x) (n x) (fderiv ℝ k x v)=0) ∧ actualGraphImmersionMaximalGauge B k n x=0:=by
 intro G h j k Q n yu isom same bl btime
 let π:E→V:=fun z=>(actualAxisRepack z).2
 have πs:ContDiff ℝ ∞ π:=contDiff_snd.comp actualAxisRepack.contDiff
 let W:Opens E:=⟨π⁻¹'(O:Set V),O.isOpen.preimage πs.continuous⟩
 let rd:V→E:=actualFillingNativeADMRead p
 let H:Cov2:=fun z=>β^2 • G z
 let a:=R x
 let z:=j a
 let N:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘j
 let Nm:=fun v=>β⁻¹ • N v
 let C₂:∀q,ContDiffOn ℝ 2 (u∘(A.chart q).symm) (A.chart q).target:=fun q=>(C q).of_le (by simp)
 let L:=D.registerSameHeight s u C₂ P
 have st(z:E):G z=G (rd (π z)):=by
   simp only [G,π,rd,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
 have gc(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i k) W:=by
   have g:ContDiffOn ℝ ∞ (fun v=>G (rd v) i k) O:=(L.metricSmooth p i k).mono inside
   exact (g.comp πs.contDiffOn (show MapsTo π W O from fun _ hz=>hz)).congr
     (fun t _=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i k) (st t))
 have gd(v:E)(hv:v∈W):(G v).det<0:=by rw [st v];exact (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p (π v) (inside hv)).1
 have gy(v:E)(hv:v∈W):(G v).transpose=G v:=by
   rw [st v,show G (rd (π v))=actualFillingADMShiftMatrix (D.metric p (π v)) (D.shift p (π v)) s from actualFilling_native_ADM_metric_reads_same_spatial_slot D s p (π v)]
   unfold actualFillingADMShiftMatrix actualRankMetric
   simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p _ (inside hv),Matrix.mul_assoc]
 have wz:z∈W:=by
   change (actualAxisRepack (actualAxisRepack.symm (h a,a))).2∈(O:Set V)
   rw [actualAxisRepack.apply_symm_apply];exact ox
 have old:=c30rTod6_each_actual_compact_ADM_zero_already_pays_its_own_smooth_future_normal_induced_Gram_and_geometric_zero_trace_everywhere_in_the_uncut_original_stationary_room
     A D s p u C P Z O inside G h (fun _ _=>rfl) (fun _ _ _=>rfl) lor
 have each:=old.2.2 a ox
 obtain ⟨_,gram,un,_,orth,mean⟩:=each
 have js:ContDiffAt ℝ 2 j a:=by
   have hc:ContDiffAt ℝ 2 h a:=(old.1.of_le (by simp)).contDiffAt (O.isOpen.mem_nhds ox)
   exact actualAxisRepack.symm.contDiff.contDiffAt.comp a (hc.prodMk contDiffAt_id)
 have gj:MetricJetAt G z:=fun i k=>((gc i k).contDiffAt (W.isOpen.mem_nhds wz)).differentiableAt (by simp)
 have scale:=c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal G j N a β βpos (isUnit_iff_ne_zero.mpr (gd z wz).ne) gj gram
 have us:chartB H z (Nm a) (Nm a)= -1:=scale.1.trans un
 have os(v:V):chartB H z (Nm a) (fderiv ℝ j a v)=0:=(scale.2.1 v).trans (by have o:chartB G (j a) (N a) (fderiv ℝ j a v)=0:=orth v;rw [o,mul_zero])
 have ma:actualGraphImmersionMaximalGauge H j Nm a=0:=by
   have z0:actualGraphImmersionMaximalGauge G j N a=0:=mean
   simpa only [H,Nm,z0,mul_zero] using scale.2.2
 have ag:IsUnit (actualGraphImmersionNativeH H j a).det:=by
   rw [show actualGraphImmersionNativeH H j a=β^2 • actualGraphImmersionNativeH G j a from physicalNativePositiveRescaleGram6 G j _ a,Matrix.det_smul]
   exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ βpos.ne')) gram.ne_zero)
 have ac(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>H z i k) W:=contDiffOn_const.mul (gc i k)
 have ad(v:E)(hv:v∈W):(H v).det≠0:=by
   change (β^2 • G v).det≠0;rw [Matrix.det_smul]
   exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ βpos.ne')) (gd v hv).ne
 have ay(v:E)(hv:v∈W):(H v).transpose=H v:=by change (β^2 • G v).transpose=β^2 • G v;rw [Matrix.transpose_smul,gy v hv]
 obtain ⟨pr,unit,tan,curv⟩:=localRegraphAtTheActualNativeIsometry6 H B F R j Nm w x W U W.isOpen U.isOpen rs js ws ac bc ad bd ay byr wz yu isom same ag us os ma bl btime
 have fu:=(c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph B w x ws (byr _ yu) (isUnit_iff_ne_zero.mpr (bd _ yu)) pr).2.1
 exact ⟨pr,unit,fu,tan,curv⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_genuine_compact_ADM_residual_supplies_its_regular_future_normal_and_zero_geometric_trace_after_its_actual_local_time_mixing_reread_in_any_positive_metric_units
