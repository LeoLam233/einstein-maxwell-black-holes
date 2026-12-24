import C30RSeatEndsTheWholeOrientedOriginalMaterialSheetUsesTheSameCountedAngularMotionAndTheSamePhysicalGeneratorReturnWithOneCommonSurfaceGravityOnEveryOrdinaryLabel
import C30RSeatEndsTheWeightedOriginalAffineParameterOfThePhysicalGeneratorIsJointlySmoothInTheSameStationaryTimeAndTheUnchangedNativeAngleR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- In the affine parameter belonging to this very original geodesic, the
parameter of the normalized clock satisfies theta'' = kappa theta'. In
particular the genuine spacetime tangent is theta' times its affine tangent,
not a vector read in an auxiliary angle surface. -/
def ActualConstantGravityOnTheOriginalMaterialSheet {C:Type*}
 (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(L:C→M×SpaceTimeModel)
 (P:ℝ→C→C)(K θ:ℝ×C→ℝ)(κ:ℝ):Prop:=
 let path:=fun t y=>(H.originalCenteredAffinePhase (L y) (θ (t,y))).1
 (∀y,StrictMono (fun t=>θ (t,y)) ∧ range (fun t=>θ (t,y))=range (fun t=>K (t,y))) ∧
 (∀t y,θ (t,y)∈H.originalCenteredAffineDomain (L y)) ∧
 (∀s t y,path (t+s) (P s y)=H.flow.eval (orientedStationaryTime up s) (path t y)) ∧
 ∀t y,∃a>0,HasDerivAt (fun u=>θ (u,y)) a t ∧ HasDerivAt (deriv (fun u=>θ (u,y))) (κ*a) t ∧
  velocity (fun u=>path u y) t=a • (H.originalCenteredAffinePhase (L y) (θ (t,y))).2

theorem every_actual_ordinary_component_has_one_normalized_clock_on_the_whole_original_material_sheet_with_constant_physical_nonaffinity_and_the_same_spacetime_translation_at_every_real_stationary_time
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R F k U b)
 (c:edgeComponents R.sectionSet)(up:Bool)(ord:∀x∈c.val,x.val.point∈(if up then H.Hplus else H.Hminus))
 (p:ℝ)(hp:0<p)(fix:∀x∈c.val,F p x=x):
 let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun x:C=>x.val.val.point
 ∃(v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(W:(z:M)→TVec z),
  H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v ∧
  (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
  ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ)(h:ℝ→ℝ)(K:ℝ×C→ℝ)(κ:ℝ),
   letI:ChartedSpace (ℝ×ℝ) C:=chart
   let θ:=fun w:ℝ×C=>nativeWeightedAffineClock (fun t y=>K (t,y)) p κ w.1 w.2
   ActualOriginalOrientedGNCClockData H Q up q L P B h K ∧
   (∀s (y:C),(P s y).val=F (orientedStationaryTime up s) y.val) ∧
   (∀y:C,(B p y).2⁻¹=Real.exp (κ*p)) ∧
   (∀s t y,K (t+s,P s y)=readLift (B s y) (K (t,y))) ∧
   (∀s t y,θ (t+s,P s y)=readLift (B s y) (θ (t,y))) ∧
   ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ θ ∧
   ActualConstantGravityOnTheOriginalMaterialSheet H up L P K θ κ:=by
 classical
 intro C Q q
 obtain ⟨v,W,mv,wt,ch,P,B,h,K,κ,data,act,marks,period,gain⟩:=
  the_ordinary_material_time_sheet_of_the_original_degree_section_keeps_the_same_counted_angular_recipients_in_every_time_and_its_true_physical_period_has_one_affine_growth_rate R dyn c up ord p hp fix
 letI :ChartedSpace (ℝ×ℝ) ↥C:=ch
 let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
 let θ:=fun w:ℝ×C=>nativeWeightedAffineClock (fun t y=>K (t,y)) p κ w.1 w.2
 let I:=𝓘(ℝ,ℝ×ℝ)
 let A:=RModel.prod I
 have fields:=data
 obtain ⟨man,zr,grp,Ps,reads,γpos,isom,qs,ks,kr,rk,vs,ir,metric,vact,vel,old,nn⟩:=fields
 letI :IsManifold I ∞ C:=man
 have kc(y:C):Continuous (fun t:ℝ=>K (t,y)):=ks.continuous.comp (continuous_id.prodMk continuous_const)
 have inc(y:C):StrictMono (fun t:ℝ=>K (t,y)):=by
  apply strictMono_of_deriv_pos
  intro t
  obtain ⟨a,ap,ha,_⟩:=vel (t,y)
  simpa only [ha.deriv] using ap
 have eq(s t:ℝ)(y:C):K (t+s,P s y)=(B s y).1+(B s y).2⁻¹*K (t,y):=by
  rw [act];unfold readLift;rw [div_eq_mul_inv];ring
 obtain ⟨shift,bounds,ran,jet⟩:=the_weighted_mean_of_the_same_affine_time_has_exact_constant_nonaffinity_on_the_whole_original_generator_and_commutes_with_its_actual_stationary_affine_transport
  (fun t y=>K (t,y)) P (fun t y=>(B t y).1) (fun t y=>(B t y).2⁻¹) p κ hp kc inc eq period gain
 have dom(t:ℝ)(y:C):θ (t,y)∈H.originalCenteredAffineDomain (L y):=by
  have ins:θ (t,y)∈range (fun r=>K (r,y)):=(ran y).2 ▸ (show θ (t,y)∈range (fun r=>θ (r,y)) from ⟨t,rfl⟩)
  obtain ⟨s,st⟩:=ins
  change K (s,y)=θ (t,y) at st
  have w: (K (s,y),y)∈SweptAffineSet (fun a y=>B a (P (-a) y)):=(kr (s,y)).1
  obtain ⟨m,hm⟩:=w
  have recv:P m (P (-m) y)=y:=by rw [←grp,add_neg_cancel,zr]
  have intr: (B m (P (-m) y)).1∈H.originalCenteredAffineDomain (L (P m (P (-m) y))):=(reads m (P (-m) y)).1
  change (B m (P (-m) y)).1=K (s,y) at hm
  rwa [recv,hm,st] at intr
 have affclock(s t:ℝ)(y:C):θ (t+s,P s y)=readLift (B s y) (θ (t,y)):=by
    change nativeWeightedAffineClock _ p κ (t+s) (P s y)=_
    rw [shift];unfold readLift;rw [div_eq_mul_inv];ring
 have smoothClock:ContMDiff A RModel ∞ θ:=the_finite_weighted_original_affine_generator_clock_is_jointly_smooth_on_all_original_times_and_the_true_angular_manifold K ks p κ hp
 refine ⟨v,W,mv,wt,ch,P,B,h,K,κ,data,marks,gain,act,affclock,smoothClock,ran,dom,?_,?_⟩
 · intro s t y
   have aff:= (genuine_affine_translation_of_the_original_maximal_parameter_domain H (L y) (L (P s y)) (orientedStationaryTime up s) (B s y) (reads s y)).2.2 _ (dom t y)
   have rr:=affclock s t y
   change (H.originalCenteredAffinePhase (L (P s y)) (θ (t+s,P s y))).1=_
   rw [rr];exact congrArg Prod.fst aff
 · intro t y
   obtain ⟨a,ap,da,dda⟩:=jet t y
   refine ⟨a,ap,da,dda,?_⟩
   let arc:=fun z:ℝ=>H.originalCenteredAffinePhase (L y) z
   let base:ℝ→M:=Prod.fst∘arc
   let rr:=θ (t,y)
   have j:=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L y)).2.2.2.2 rr (dom t y)
   have vl:velocity base rr=(arc rr).2:=j.physical_jet.2
   have der:HasDerivAt (fun u:ℝ=>θ (u,y)) a t:=da
   have z:=mfderiv_comp_apply t j.physical_jet.1 (mdifferentiableAt_iff_differentiableAt.mpr der.differentiableAt) (1:ℝ)
   change velocity (base∘(fun u:ℝ=>θ (u,y))) t=mfderiv RModel STModel base rr (mfderiv RModel RModel (fun u:ℝ=>θ (u,y)) t (1:ℝ)) at z
   have scalar:mfderiv RModel RModel (fun u:ℝ=>θ (u,y)) t (1:ℝ)=a:=by rw [mfderiv_eq_fderiv];exact der.deriv
   rw [scalar] at z
   have sm:mfderiv RModel STModel base rr a=a • velocity base rr:=by
    let T:ℝ→L[ℝ]SpaceTimeModel:=mfderiv RModel STModel base rr
    change T a=a • T (1:ℝ)
    rw [←T.map_smul];simp
   exact z.trans (sm.trans (congrArg (fun u:SpaceTimeModel=>a • u) vl))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_ordinary_component_has_one_normalized_clock_on_the_whole_original_material_sheet_with_constant_physical_nonaffinity_and_the_same_spacetime_translation_at_every_real_stationary_time
