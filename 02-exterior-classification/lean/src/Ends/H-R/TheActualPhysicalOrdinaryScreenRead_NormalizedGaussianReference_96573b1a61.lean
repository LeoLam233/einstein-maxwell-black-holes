import C30RSeatEndsTheNormalizedPositiveGravityPhysicalEndOwnsItsWholeCanonicalSignedGaussianAtlasWithTheContinuousOriginalTripletAndItsTrueTimeGeneratorOnThoseVerySameRooms
import C30RSeatEndsTheContinuousSignedADMTripletAtAnOrdinaryRindlerFootIsExactlyTheOneTrueWholeEndTraceEvenThoughTheGenuineAffineTimeDivergesR2
import C30RSeatEndsTheTrueOrdinaryAngularGeneratorOnItsSignedRindlerFootHasExactlyTheSignedDerivativeOfItsOwnStationaryFlowInTheActualReceivingAngleR2
import C30RSeatEndsAnyOriginalCountedOrdinaryGaussianSpacetimeOwnsASingleSmoothAngularADMPotentialTripleThroughUnboundedPhysicalTimeAndEveryMovingLabelWithTheSameTrace
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- The physical section may move in the affine parameter.  Its induced screen
does not, and the stationary flow is an actual spacetime isometry. -/
theorem the_screen_of_the_actual_normalized_ordinary_Gaussian_model_is_preserved_at_every_time_by_its_own_stationary_action_without_a_separate_angular_isometry_assumption
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let γ:=c30rTod5MeasuredOrdinaryAxisAngularScreen H V
 ∀t y p q,γ (D.P.eval t y) (mfderiv PC PC (D.P.eval t) y p) (mfderiv PC PC (D.P.eval t) y q)=γ y p q:=by
 classical
 letI:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro γ
 obtain ⟨_,_,_,_,_,_,_,_,ps,vs,_,metric,_,_,_,phase,_⟩:=model
 let Q:=if up then H else H.horizonTimeReverse
 have qg:Q.g=H.g:=by cases up <;>rfl
 let A:=RModel.prod PC
 let Vt:=fun (t:ℝ)(y:↥c.val)=>V (t,y)
 have vd(t:ℝ):ContMDiff PC STModel ∞ (Vt t):=vs.comp (contMDiff_const.prodMk contMDiff_id)
 have col (t:ℝ)(y:↥c.val)(v:Ω):mfderiv PC STModel (Vt t) y v=mfderiv A STModel V (t,y) (0,v):=by
   let ins:=fun z:↥c.val=>(t,z)
   have io:MDifferentiableAt PC A ins y:=mdifferentiableAt_const.prodMk mdifferentiableAt_id
   have gi:mfderiv PC A ins y v=((0:ℝ),v):=by
     rw [show ins=(fun z:↥c.val=>((fun _:↥c.val=>t) z,id z)) from rfl,
       mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,mfderiv_const,mfderiv_id];rfl
   have hit:=mfderiv_comp_apply (I:=PC) (I':=A) (I'':=STModel) y
     (vs.contMDiffAt.mdifferentiableAt (by simp)) io v
   exact hit.trans (congrArg (mfderiv A STModel V (t,y)) gi)
 have fixed(t:ℝ)(y:↥c.val)(p q:Ω):H.g (Vt t y) (mfderiv PC STModel (Vt t) y p) (mfderiv PC STModel (Vt t) y q)=γ y p q:=by
   let L (s:ℝ):ℝ×Ω→L[ℝ]E:=mfderiv A STModel V (s,y)
   have h(t:ℝ):H.g (V (t,y)) (L t (0,p)) (L t (0,q))=H.actualOrdinarySectionForm (fun z:↥c.val=>z.val.val.point) y p q:=by
     rw [←qg];exact metric (t,y) (0,p) (0,q)
   have lhs: H.g (Vt t y) (mfderiv PC STModel (Vt t) y p) (mfderiv PC STModel (Vt t) y q)=H.g (V (t,y)) (L t (0,p)) (L t (0,q)):=congrArg₂ (fun a b:E=>H.g (Vt t y) a b) (col t y p) (col t y q)
   exact lhs.trans ((h t).trans (h 0).symm)
 intro t y p q
 let τ:=orientedStationaryTime up t
 let P:=D.P.eval t
 let F₀:=H.flow.eval τ
 have hit(z:↥c.val):F₀ (Vt 0 z)=Vt t (P z):=by
   have h:=congrArg Prod.fst (phase t (0,z))
   change F₀ (Vt 0 z)=V ((0:ℝ)+t,P z) at h
   simpa only [zero_add] using h
 have maps:Vt t∘P=F₀∘Vt 0:=funext (fun z=>(hit z).symm)
 have pd:ContMDiff PC PC ∞ P:=ps.comp (contMDiff_const.prodMk contMDiff_id)
 let L:=mfderiv PC PC P y
 let F':=mfderiv STModel STModel F₀ (Vt 0 y)
 have vread(a:Ω):mfderiv PC STModel (Vt t) (P y) (L a)=F' (mfderiv PC STModel (Vt 0) y a):=by
   have a₁:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=STModel) y ((vd t).contMDiffAt.mdifferentiableAt (by simp)) (pd.contMDiffAt.mdifferentiableAt (by simp)) a
   have a₂:=mfderiv_comp_apply (I:=PC) (I':=STModel) (I'':=STModel) y ((H.metric_stationary τ).1.contMDiffAt.mdifferentiableAt (by simp)) ((vd 0).contMDiffAt.mdifferentiableAt (by simp)) a
   exact a₁.symm.trans ((congrArg (fun h:↥c.val→M=>mfderiv PC STModel h y a) maps).trans a₂)
 let a:=mfderiv PC STModel (Vt 0) y p
 let b:=mfderiv PC STModel (Vt 0) y q
 have h₁:=congrArg₂ (fun l r:E=>H.g (Vt t (P y)) l r) (vread p) (vread q)
 have h₂:=congrArg (fun m:M=>H.g m (F' a) (F' b)) (hit y).symm
 exact (fixed t (P y) (L p) (L q)).symm.trans (h₁.trans (h₂.trans (((H.metric_stationary τ).2 (Vt 0 y) a b).symm.trans (fixed 0 y p q))))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_screen_of_the_actual_normalized_ordinary_Gaussian_model_is_preserved_at_every_time_by_its_own_stationary_action_without_a_separate_angular_isometry_assumption
