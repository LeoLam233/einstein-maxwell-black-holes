import C30RTod5TheSameUncutNativeStationaryHeightReadsEachFilledZerosOriginalClassicalEquationR2
import C30RTod5TheSameNonstationaryTiltedPhysicalGraphNormalIsSmoothOnItsTruePositivePressureRoomR2
import C30RTod6TheSameTrueSmoothPuncturedFiniteLimitRecoversItsGeometricZeroTraceInItsOwnActualFutureNormalFromItsFullNonstationaryEquation
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {B:Type*} [TopologicalSpace B][T2Space B][ChartedSpace V B][IsManifold CutModel ∞ B]

/-- Keep the genuine height and base in the frozen temporal derivative. It vanishes
in the actual stationary native room, before any rotating change of observer. -/
theorem c30rTod6_the_genuine_uncut_stationary_ADM_room_has_zero_original_lower_source_at_every_height_and_slope_over_its_registered_base
 (A:ActualSpatialMetricAtlas B)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(p:B)(G:Cov2)(y:V)
 (read:∀t:ℝ,G (actualAxisRepack.symm (t,y))=D.metricAt s p (actualAxisRepack.symm (t,y)))
 (t:ℝ)(k:V):actualGraphVerticalOriginalLowerSource G (y,t,k)=0:=by
 have tr(i:Ix4):(fun h:ℝ=>actualGraphVerticalFrozenJetFlux G i (y,h,k))=
     fun h:ℝ=>actualGraphVerticalFrozenJetFlux (D.metricAt s p) i (y,h,k):=by
   funext h
   simp only [actualGraphVerticalFrozenJetFlux,actualGraphVerticalPhysicalFlux,chartVolumeDensity,
     stationaryGraphNormalCoord,stationaryGraphPressure,read h]
 have same(i:Ix4):actualGraphVerticalFrozenJetTimeSource G i (y,t,k)=
     actualGraphVerticalFrozenJetTimeSource (D.metricAt s p) i (y,t,k):=by
   change (fderiv ℝ (fun h:ℝ=>actualGraphVerticalFrozenJetFlux G i (y,h,k)) t) 1=_
   rw [tr i]
   rfl
 have eq:actualGraphVerticalOriginalLowerSource G (y,t,k)=
     actualGraphVerticalOriginalLowerSource (D.metricAt s p) (y,t,k):=by
   simp only [actualGraphVerticalOriginalLowerSource,same]
 exact eq.trans (actualFilling_native_ADM_original_lower_time_source_vanishes_on_the_same_full_jet A D s p _)

/-- A genuine stationary physical residual on the compact filling already produces
the uncut graph's actual smooth future unit normal and zero second-fundamental
trace on its Lorentz part. It supplies both inputs needed before transporting to a
time-mixing finite-end writer. The original parameter s is unrestricted. -/
theorem c30rTod6_each_actual_compact_ADM_zero_already_pays_its_own_smooth_future_normal_induced_Gram_and_geometric_zero_trace_everywhere_in_the_uncut_original_stationary_room
 (A:ActualSpatialMetricAtlas B)(D:ActualFillingNativeADMAtlas A)(s:ℝ)(p:B)(u:B→ᵇℝ)
 (C:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
 (P:D.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A D s u=0)
 (O:Opens V)(inside:(O:Set V)⊆(A.chart p).target)(G:Cov2)(w:V→ℝ)
 (readH:EqOn w (u∘(A.chart p).symm) O)
 (readG:∀t y,y∈O→G (actualAxisRepack.symm (t,y))=D.metricAt s p (actualAxisRepack.symm (t,y)))
 (lor:∀y∈O,∃L:E≃L[ℝ]E,∀a b,chartB G (actualAxisRepack.symm (0,y)) a b=graphMinkowskiPair (L a) (L b)):
 let j:=actualGraphTiltedRepackImmersion w
 let P₀:=actualGraphVerticalPhysicalSlope w
 let n:=stationaryGraphNormalCoord G P₀∘j
 ContDiffOn ℝ ∞ w O ∧ ContDiffOn ℝ ∞ n O ∧ ∀x∈O,
  0<stationaryGraphPressure G P₀ (j x) ∧
  IsUnit (actualGraphImmersionNativeH G j x).det ∧ chartB G (j x) (n x) (n x)= -1 ∧
  chartB G (j x) (n x) (eAxis 0)<0 ∧ (∀v,chartB G (j x) (n x) (fderiv ℝ j x v)=0) ∧
  actualGraphImmersionMaximalGauge G j n x=0:=by
 intro j P₀ n
 obtain ⟨ws,kin⟩:=c30rTod5_each_filled_physical_zero_pays_the_same_uncut_classical_stationary_flux_normal_pressure_and_lapse
   A D s p u C P zero O O.isOpen inside G w readH readG
 have pr(x:V)(hx:x∈O):0<stationaryGraphPressure G P₀ (j x):=(kin x hx).1
 let π:E→V:=fun z=>(actualAxisRepack z).2
 have πs:ContDiff ℝ ∞ π:=contDiff_snd.comp actualAxisRepack.contDiff
 let W:Opens E:=⟨π⁻¹'(O:Set V),O.isOpen.preimage πs.continuous⟩
 let rd:V→E:=actualFillingNativeADMRead p
 let c₂:∀q,ContDiffOn ℝ 2 (u∘(A.chart q).symm) (A.chart q).target:=fun q=>(C q).of_le (by simp)
 let U:=D.registerSameHeight s u c₂ P
 have ev(t:ℝ)(y:V)(oy:y∈O):G (actualAxisRepack.symm (t,y))=D.metricAt s p (rd y):=by
   rw [readG t y oy]
   simp only [rd,actualFillingNativeADMRead,ActualFillingNativeADMAtlas.metricAt,ContinuousLinearEquiv.apply_symm_apply]
 have read(z:E)(hz:z∈W):G z=D.metricAt s p (rd (π z)):=by
   have h:=ev (actualAxisRepack z).1 (π z) hz
   simpa only [π,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply] using h
 have gs(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i k) W:=by
   have sd:ContDiffOn ℝ ∞ (fun y=>D.metricAt s p (rd y) i k) O:=(U.metricSmooth p i k).mono inside
   exact (sd.comp πs.contDiffOn (show MapsTo π W O from fun _ hz=>hz)).congr
     (fun z hz=>congrArg (fun a:Matrix Ix4 Ix4 ℝ=>a i k) (read z hz))
 have gd(z:E)(hz:z∈W):(G z).det<0:=by
   rw [read z hz];exact (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p (π z) (inside hz)).1
 have sy(z:E)(hz:z∈W):(G z).transpose=G z:=by
   rw [read z hz,show D.metricAt s p (rd (π z))=actualFillingADMShiftMatrix (D.metric p (π z)) (D.shift p (π z)) s
     from actualFilling_native_ADM_metric_reads_same_spatial_slot D s p (π z)]
   unfold actualFillingADMShiftMatrix actualRankMetric
   simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p _ (inside hz),Matrix.mul_assoc]
 have lc(z:E)(hz:z∈W):∃L:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (L a) (L b):=by
   obtain ⟨L,l⟩:=lor (π z) hz
   have zz:G z=G (actualAxisRepack.symm (0,π z)):=(read z hz).trans (ev 0 (π z) hz).symm
   refine ⟨L,?_⟩
   intro a b
   calc
    chartB G z a b=chartB G (actualAxisRepack.symm (0,π z)) a b:=by simp only [chartB_eval,zz]
    _=graphMinkowskiPair (L a) (L b):=l a b
 have jw:MapsTo j O W:=by
   intro x hx
   change (actualAxisRepack (actualAxisRepack.symm (w x,x))).2∈(O:Set V)
   rw [actualAxisRepack.apply_symm_apply]
   exact hx
 have law(x:V)(hx:x∈O):actualGraphTiltedWrittenJetResidual (fun i=>actualGraphVerticalFrozenJetFlux G i.succ)
     (actualGraphVerticalOriginalLowerSource G) (actualGraphFullJetDisplay w x) (graphCoreHessian w x)=0:=by
   obtain ⟨V₀,jx,fs,_⟩:=actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives G W W.isOpen gs gd w x (jw hx) (pr x hx)
   have ws₂:ContDiffAt ℝ 2 w x:=(ws.of_le (by simp)).contDiffAt (O.isOpen.mem_nhds hx)
   rw [actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation _ _ w x
     (ws₂.differentiableAt (by norm_num)) ((ws₂.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
     (fun i=>((fs i.succ).contDiffAt (V₀.isOpen.mem_nhds jx)).differentiableAt (by simp)),(kin x hx).2.1]
   have l:=c30rTod6_the_genuine_uncut_stationary_ADM_room_has_zero_original_lower_source_at_every_height_and_slope_over_its_registered_base A D s p G x (fun t=>readG t x hx) (w x) (actualGraphFullJetDisplay w x).2.2
   change 0-actualGraphVerticalOriginalLowerSource G (x,w x,(actualGraphFullJetDisplay w x).2.2)=0
   rw [l,sub_zero]
 have geo:=c30rTod6_the_true_smooth_punctured_limit_solves_the_actual_geometric_maximal_equation_with_its_own_nonstationary_future_normal_and_induced_gram G w O W gs gd sy lc (ws.of_le (by simp)) jw pr law
 have ns:=c30rTod5_the_actual_positive_pressure_along_the_same_tilted_graph_makes_its_exact_written_normal_smooth G w O W O.isOpen ws gs (fun z hz=>(gd z hz).ne) jw pr
 exact ⟨ws,ns,fun x hx=>⟨pr x hx,geo x hx⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_genuine_uncut_stationary_ADM_room_has_zero_original_lower_source_at_every_height_and_slope_over_its_registered_base
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_actual_compact_ADM_zero_already_pays_its_own_smooth_future_normal_induced_Gram_and_geometric_zero_trace_everywhere_in_the_uncut_original_stationary_room
