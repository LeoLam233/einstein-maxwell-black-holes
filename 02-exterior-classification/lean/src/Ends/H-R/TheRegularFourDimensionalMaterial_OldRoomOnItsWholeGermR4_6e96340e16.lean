import C30RSeatEndsTheOneActualInstalledRawSwitchFieldReadsItsTrueTerminalMetricAndFirstJetUnderAnyGenuineSpacetimeReparametrizationOnItsWholePositiveOverlap
import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3
import C30RSeatEndsOneTrueStationaryTranslationOfASignedPhysicalGaussianRoomCarriesItsFullRankAndAllComponentsOfTheOriginalMetricAndMaxwellTensorR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 ClassificationInput Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
private theorem regularRawJacobian (W:E→E)(x:E)(df:DifferentiableAt ℝ W x)(rank:Injective (fderiv ℝ W x)):
 IsUnit (actualChartJacobian W x).det:=by
 let L:=fderiv ℝ W x
 let A:E≃L[ℝ]E:=(LinearEquiv.ofBijective L.toLinearMap ⟨rank,LinearMap.injective_iff_surjective.mp rank⟩).toContinuousLinearEquiv
 have mat:actualChartJacobian W x=fluxTransferMatrix L:=by
   ext i j;exact (actual_axis_jacobian W x df i j).trans (fluxTransferMatrix_apply L i j).symm
 rw [mat,fluxTransferMatrix_det];exact A.toLinearEquiv.isUnit_det'


/-- In an arbitrary original stationary room, the coordinate change is read
from the very same actual time and material orbit. No separately prescribed
smooth reparametrization or choice of Cauchy inverse accompanies it. -/
theorem the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(t:E→ℝ)(q:E→Q)(p:Q)(z:E)(reg:PhysicalRegularAt X z)
 (same:X=ᶠ[𝓝 z]fun w:E=>(N.product (t w,q w)).val):
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 let e:=extChartAt CutModel p
 let F:=fun w:E=>actualAxisRepack.symm (t w,e (q w))
 q z∈e.source→ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
 (∀w:E,actualAxisRepack (F w)=(t w,e (q w))) ∧ X=ᶠ[𝓝 z](c30rSourceRoom N p)∘F ∧
 ∀s:ℝ,(fun w:E=>(actualChartJacobian F w).transpose*c30rGSharpFromOriginal N Qe p s (F w)*actualChartJacobian F w)
      =ᶠ[𝓝 z]restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s):=by
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
 intro e F near
 let Y:=fun w:E=>N.product (t w,q w)
 have ys:ContMDiffAt STModel STModel ∞ Y z:=by
   apply (ContMDiffAt.subtypeVal_comp_iff (I:=STModel) (I':=STModel) H.actualOutsideOpen Y z).mp
   exact reg.1.congr_of_eventuallyEq same.symm
 have pair:ContMDiffAt STModel (RModel.prod CutModel) ∞ (fun w:E=>(t w,q w)) z:=by
   have y:=N.productInverseSmooth.contMDiffAt.comp z ys
   simpa only [Function.comp_def,Y,Equiv.symm_apply_apply] using y
 have tt:ContMDiffAt STModel RModel ∞ t z:=contMDiffAt_fst.comp z pair
 have qs:ContMDiffAt STModel CutModel ∞ q z:=contMDiffAt_snd.comp z pair
 have ec:ContMDiffAt CutModel 𝓘(ℝ,SpaceModel) ∞ e (q z):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using near)
 have fc:ContDiffAt ℝ ∞ F z:=actualAxisRepack.symm.contDiff.contDiffAt.comp z ((contMDiffAt_iff_contDiffAt.mp tt).prodMk (contMDiffAt_iff_contDiffAt.mp (ec.comp z qs)))
 have slots(w:E):actualAxisRepack (F w)=(t w,e (q w)):=actualAxisRepack.apply_symm_apply _
 have qmem:∀ᶠ w in 𝓝 z,q w∈e.source:=qs.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds near)
 have hit(w:E)(hw:q w∈e.source):c30rInsideSource H p (F w):=by
   change (actualAxisRepack (F w)).2∈e.target
   rw [slots];exact e.map_source hw
 have event:X=ᶠ[𝓝 z](c30rSourceRoom N p)∘F:=by
   filter_upwards [same,qmem] with w s h
   rw [s];change _=(N.product ((actualAxisRepack (F w)).1,e.symm (actualAxisRepack (F w)).2)).val
   rw [slots,e.left_inv h]
 have df:=fc.differentiableAt (by simp)
 have der:=event.mfderiv_eq (I:=STModel) (I':=STModel)
 rw [mfderiv_comp z ((c30rSourceRoomSmooth N p (F z) (hit z near)).mdifferentiableAt (by simp)) df.mdifferentiableAt,mfderiv_eq_fderiv] at der
 have inj:Injective (fderiv ℝ F z):=by
   intro u v h
   apply reg.2
   rw [der];exact congrArg (mfderiv STModel STModel (c30rSourceRoom N p) (F z)) h
 have dn:∀ᶠ w in 𝓝 z,DifferentiableAt ℝ F w:=
   ((fc.of_le (by simp):ContDiffAt ℝ 1 F z).eventually (by norm_num)).mono (fun _ hw=>hw.differentiableAt (by simp))
 refine ⟨fc,regularRawJacobian F z df inj,slots,event,?_⟩
 intro s
 filter_upwards [qmem,dn,event.eventuallyEq_nhds] with w hw fw eq
 let V:=c30rSourceRoom N p
 let g:=c30rGlobalSharpTensor Qe s
 have dv:MDifferentiableAt STModel STModel V (F w):=(c30rSourceRoomSmooth N p (F w) (hit w hw)).mdifferentiableAt (by simp)
 have tensor:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut V X g F w fw dv eq
 have raw:c30rGSharpFromOriginal N Qe p s (F w)=restMassActualNativeSpacetimeTensorPull V g (F w):=by
   funext i j;exact c30rEveryChartReadsSameSharpGlobalTensor N Qe p s (F w) (hit w hw) i j
 rw [raw];exact tensor.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ
