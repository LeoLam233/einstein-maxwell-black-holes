import C30RSeatEndsTheExactExtremeSharpMetricAtEveryActualAngularMarkHasTheNativeRankOneScreenAndPositiveCommonDilatonOfItsLiteralLimitingErnstTripleR4
namespace EMClassification.C30RSeatEnds
open Set Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Filter Topology Tod3.StationaryTransform Tod3.StationaryRicci Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "E₈" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



theorem the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(s t:ℝ)(x:M)(hx:x∈H.outside)
 (u v:TVec x):
 let F:=H.flow.eval t
 let L:=mfderiv STModel STModel F x
 c30rGlobalSharpTensor Q s (F x) (L u) (L v)=c30rGlobalSharpTensor Q s x u v:=by
 intro F L
 have gg(i j:TVec x):H.g (F x) (L i) (L j)=H.g x i j:=((H.metric_stationary t).2 x i j).symm
 have mv:L (H.T x)=H.T (F x):=stationaryGenerator_pushforward H.flow H.T H.complete_generator t x ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
 have sq:H.g (F x) (H.T (F x)) (H.T (F x))=H.g x (H.T x) (H.T x):=by rw [←mv];exact gg _ _
 have cov(i:TVec x):H.g (F x) (H.T (F x)) (L i)=H.g x (H.T x) i:=by rw [←mv];exact gg _ _
 have a:Q.a (F x)=Q.a x:=Q.aFlow x hx t
 have b:Q.b (F x)=Q.b x:=Q.bFlow x hx t
 have ψ:Q.ψ (F x)=Q.ψ x:=Q.twistFlow x hx t
 have d:actualPhysicalD H Q.a Q.b Q.ψ s (F x)=actualPhysicalD H Q.a Q.b Q.ψ s x:=by
   simp only [actualPhysicalD,actualPhysicalChi,actualPhysicalErnst,Function.comp_apply,sq,a,b,ψ]
 have f:c30rOriginalF H (F x)=c30rOriginalF H x:=congrArg Neg.neg sq
 have scale:c30rSharpFactor Q s (F x)=c30rSharpFactor Q s x:=by simp only [c30rSharpFactor,c30rGlobalL,d,f]
 have rank:c30rRankWeight H s (F x)=c30rRankWeight H s x:=by simp only [c30rRankWeight,f]
 rw [c30rGlobalSharpEval,c30rGlobalSharpEval,scale,rank,gg,cov,cov]

theorem the_positive_half_of_the_same_signed_deformed_material_tensor_is_equivariant_under_its_actual_original_stationary_germ_on_every_tangent_pair
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(s t:ℝ)
 (X:E→M)(B:E→E)(z:E)(reg:ContMDiffAt STModel STModel ∞ X (B z))(smooth:ContMDiffAt STModel STModel ∞ X z)
 (bs:ContDiffAt ℝ ∞ B z)(out:X z∈H.outside)(eq:(X∘B)=ᶠ[𝓝 z] (H.flow.eval t)∘X)
 (u v:E):
 let g:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)
 chartB g (B z) (fderiv ℝ B z u) (fderiv ℝ B z v)=chartB g z u v:=by
 intro g
 have ph:MDifferentiableAt STModel STModel B z:=mdifferentiableAt_iff_differentiableAt.mpr (bs.differentiableAt (by simp))
 have fs:ContMDiff STModel STModel ∞ (H.flow.eval t):=(H.metric_stationary t).1
 have d:=eq.mfderiv_eq (I:=STModel) (I':=STModel)
 rw [mfderiv_comp z (reg.mdifferentiableAt (by simp)) ph,
     mfderiv_comp z (fs.mdifferentiable (by simp) _) (smooth.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at d
 have cols(k:E):mfderiv STModel STModel X (B z) (fderiv ℝ B z k)=
    mfderiv STModel STModel (H.flow.eval t) (X z) (mfderiv STModel STModel X z k):=DFunLike.congr_fun d k
 have base:X (B z)=H.flow.eval t (X z):=eq.eq_of_nhds
 have native(p:E)(u v:E):chartB g p u v=c30rGlobalSharpTensor Q s (X p) (mfderiv STModel STModel X p u) (mfderiv STModel STModel X p v):=by
   change chartB (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)) p u v=_
   let L:E→L[ℝ]TVec (X p):=mfderiv STModel STModel X p
   symm
   change c30rGlobalSharpTensor Q s (X p) (L u) (L v)=_
   rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
   simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,_root_.smul_apply,chartB_axes]
   rfl
 rw [native,native,cols,cols,base]
 exact the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter Q s t (X z) out _ _

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_full_actual_horizontal_metric_of_the_original_physical_Ernst_triple_is_preserved_on_the_true_exterior_by_its_entire_Killing_flow_at_every_parameter
#print axioms EMClassification.C30RSeatEnds.the_positive_half_of_the_same_signed_deformed_material_tensor_is_equivariant_under_its_actual_original_stationary_germ_on_every_tangent_pair
