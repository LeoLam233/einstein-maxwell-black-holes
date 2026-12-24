import C30RTod6ThePhysicalUnitObserverOnEachTruePositiveComparisonSphereEqualsTheOriginalFillingNormalUpToItsActualTimeHandFromItsThreeTangentSlotsAlone
import C30RTod6TheSameReflectedFiniteLimitAndItsActualMovingRoofSamplesPopulateThePhysicalRimExtractionItselfWithoutRegisteringAnotherObserverNormalOrPressureLimit
import C30RTod6OneMovingPhysicalCutOfTheOriginalPositiveFillingsPaysAllRegularFirstJetsByItsTrueSpacelikeRadialJacobianInsteadOfAnotherCompactnessExtraction

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private def tod6PutTheTrueRegularSlots:P→L[ℝ]V:=
 (ContinuousLinearMap.fst ℝ ℝ Ω).smulRight (endUnitAxis 0)+
 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Ω)).smulRight (endUnitAxis 1)+
 ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Ω)).smulRight (endUnitAxis 2)

private theorem tod6_stored_two_angular_and_one_regular_slot_are_the_original_three_columns(p:P):
 tod6PutTheTrueRegularSlots p=c30rTod6ActualRegularAngularPoint p:=by rfl

private theorem tod6_read_true_regular_slots(p:P):
 c30rTod6ActualRegularAngularSlots (tod6PutTheTrueRegularSlots p)=p:=by
 rw [tod6_stored_two_angular_and_one_regular_slot_are_the_original_three_columns]
 change ((c30rTod6ActualRegularAngularPoint p) 0,(c30rTod6ActualRegularAngularPoint p) 1,(c30rTod6ActualRegularAngularPoint p) 2)=p
 ext <;> simp [c30rTod6ActualRegularAngularPoint,endUnitAxis]
private theorem tod6_put_true_regular_slots(v:V):
 tod6PutTheTrueRegularSlots (c30rTod6ActualRegularAngularSlots v)=v:=by
 rw [tod6_stored_two_angular_and_one_regular_slot_are_the_original_three_columns]
 apply PiLp.ext; intro i;fin_cases i <;> simp [c30rTod6ActualRegularAngularPoint,c30rTod6ActualRegularAngularSlots,endUnitAxis]

private theorem tod6_surjectivity_of_the_true_radial_angular_derivative
 (X:P→ℝ)(p:P)(dx:DifferentiableAt ℝ X p)(column:fderiv ℝ X p (1,0)≠0):
 let R:=fun a:P=>(X a,a.2)
 DifferentiableAt ℝ R p ∧ Function.Surjective (fderiv ℝ R p):=by
 intro R
 let L:=fderiv ℝ X p
 have dR:HasFDerivAt R (L.prod (ContinuousLinearMap.snd ℝ ℝ Ω)) p:=dx.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ Ω).hasFDerivAt
 refine ⟨dR.differentiableAt,?_⟩
 intro q
 let α:ℝ:=(q.1-L (0,q.2))/(L (1,0))
 refine ⟨(α,q.2),?_⟩
 rw [dR.fderiv]
 apply Prod.ext
 · change L (α,q.2)=q.1
   have fac:((α,q.2):P)=α • ((1,0):P)+(0,q.2):=by simp
   rw [fac,map_add,map_smul,smul_eq_mul]
   have nz:L (1,0)≠0:=column
   dsimp only [α];field_simp [nz] <;> ring
 · rfl

private theorem tod6_same_positive_time_has_an_invertible_radial_angular_read
 (t:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p)(pos:0<deriv (fun l:ℝ=>l*Real.cosh (t (l,p.2))) p.1):
 DifferentiableAt ℝ (c30rTod6MovingTrueRindlerSpace t) p ∧
 Function.Surjective (fderiv ℝ (c30rTod6MovingTrueRindlerSpace t) p):=by
 let f:=fun a:P=>a.1*Real.cosh (t a)
 have df:DifferentiableAt ℝ f p:=differentiableAt_fst.mul ((Real.hasDerivAt_cosh (t p)).differentiableAt.comp p dt)
 have path:HasDerivAt (fun l:ℝ=>(l,p.2)) (1,0) p.1:=(hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
 have rr:HasFDerivAt f (fderiv ℝ f p) ((fun l:ℝ=>(l,p.2)) p.1):=df.hasFDerivAt
 have eq:HasDerivAt (f ∘ fun l:ℝ=>(l,p.2)) (fderiv ℝ f p (1,0)) p.1:=rr.comp_hasDerivAt p.1 path
 have pos':0<fderiv ℝ f p (1,0):=pos.trans_eq eq.deriv
 change DifferentiableAt ℝ (fun a:P=>(f a,a.2)) p ∧ Function.Surjective (fderiv ℝ (fun a:P=>(f a,a.2)) p)
 exact tod6_surjectivity_of_the_true_radial_angular_derivative f p df pos'.ne'

private theorem tod6_the_true_three_regular_slots_preserve_radial_angular_surjectivity
 (R:P→P)(p:P)(dr:DifferentiableAt ℝ R p)(onto:Surjective (fderiv ℝ R p)):
 DifferentiableAt ℝ (tod6PutTheTrueRegularSlots ∘ R) p ∧
 Surjective (fderiv ℝ (tod6PutTheTrueRegularSlots ∘ R) p):=by
 have dd:HasFDerivAt (tod6PutTheTrueRegularSlots ∘ R) (tod6PutTheTrueRegularSlots.comp (fderiv ℝ R p)) p:=
   tod6PutTheTrueRegularSlots.hasFDerivAt.comp p dr.hasFDerivAt
 refine ⟨dd.differentiableAt,?_⟩
 rw [dd.fderiv]
 intro q
 obtain ⟨a,ha⟩:=onto (c30rTod6ActualRegularAngularSlots q)
 refine ⟨a,?_⟩
 change tod6PutTheTrueRegularSlots (fderiv ℝ R p a)=q
 rw [ha];exact tod6_put_true_regular_slots q

private theorem tod6_each_actual_regular_tangent_leg_lifts_through_an_equal_immersion_germ
 (T:P→V)(Z:P→E)(j:V→E)(p:P)(dt:DifferentiableAt ℝ T p)(surj:Surjective (fderiv ℝ T p))
 (dj:DifferentiableAt ℝ j (T p))(eq:(j∘T)=ᶠ[𝓝 p] Z):
 ∀u:V,∃e:P, fderiv ℝ Z p e=fderiv ℝ j (T p) u:=by
 have h:fderiv ℝ (j∘T) p=(fderiv ℝ j (T p)).comp (fderiv ℝ T p):=
   (dj.hasFDerivAt.comp p dt.hasFDerivAt).fderiv
 intro u
 obtain ⟨e,here⟩:=surj u
 use e
 rw [←eq.fderiv_eq,h,ContinuousLinearMap.comp_apply,here]

private theorem tod6_same_regular_graph_has_its_hyperbolic_immersion_germ
 (R:P→P)(W w:P→ℝ)(p:P)(same:(w∘R)=ᶠ[𝓝 p] W)(dw:DifferentiableAt ℝ w (R p)):
 let T:P→V:=tod6PutTheTrueRegularSlots ∘ R
 let b:=w∘c30rTod6ActualRegularAngularSlots
 let Z:=fun a:P=>actualAxisRepack.symm (W a,T a)
 let j:=actualGraphTiltedRepackImmersion b
 DifferentiableAt ℝ b (T p) ∧ DifferentiableAt ℝ j (T p) ∧ (j∘T)=ᶠ[𝓝 p] Z:=by
 intro T b Z j
 have inv(a:P):c30rTod6ActualRegularAngularSlots (T a)=R a:=tod6_read_true_regular_slots (R a)
 have ds:DifferentiableAt ℝ w (c30rTod6ActualRegularAngularSlots (T p)):=by rw [inv p];exact dw
 have bx:DifferentiableAt ℝ b (T p):=ds.comp (T p) c30rTod6ActualRegularAngularSlots.differentiableAt
 have dj:DifferentiableAt ℝ j (T p):=actualAxisRepack.symm.differentiableAt.comp (T p) (bx.prodMk differentiableAt_id)
 refine ⟨bx,dj,?_⟩
 filter_upwards [same] with a h
 change actualAxisRepack.symm (w (c30rTod6ActualRegularAngularSlots (T a)),T a)=actualAxisRepack.symm (W a,T a)
 rw [inv a,show w (R a)=W a from h]

/-- The observer of the original filling is compared using only the tangent
columns of its actual hyperbolic parametrization. The radial Jacobian of the
same positive roof, and the germ supplied by the ordinary inverse, transport
these columns onto the three actual regular tangent axes. There is no input
normal, equality of planes, or registration in *regular* coordinates. -/
theorem c30rTod6_the_actual_unit_normal_on_the_original_hyperbolic_comparison_sphere_is_the_same_registered_regular_observer_up_to_hand_without_even_supplying_its_regular_tangent_columns
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν s:ℝ)(t w:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p):
 let R:=c30rTod6MovingTrueRindlerSpace t
 let W:=c30rTod6MovingTrueRindlerTime t
 let Y:=c30rTod6ActualRegularAngularPoint
 let C:=c30rTod6ActualRegularAngularSlots
 let T:=fun a=>Y (R a)
 let Z:=fun a=>actualAxisRepack.symm (W a,T a)
 let b:=w∘C
 let x:=T p
 let z:=actualGraphTiltedRepackImmersion b x
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let y:=X (F z)
 let J:E→L[ℝ]TVec y:=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 let o:=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν s z (actualGraphVerticalPhysicalSlope b)
 (w∘R)=ᶠ[𝓝 p]W→DifferentiableAt ℝ w (R p)→
 0<deriv (fun l:ℝ=>l*Real.cosh (t (l,p.2))) p.1→
 0<c30rGlobalL Q s y→(G z).transpose=G z→IsUnit (G z).det→
 (∃A:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (A u) (A v))→
 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope b) z→
 ∀m:TVec y,c30rGlobalBaseTensor Q s y m m= -1→
 (∀e:P,c30rGlobalBaseTensor Q s y m (J (fderiv ℝ Z p e))=0)→
 (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=o ∨
 (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver o:=by
 intro R W Y C T Z b x z F y J G o same dw pos lp sym det lor pressure m unit orth
 obtain ⟨dR,sR⟩:=tod6_same_positive_time_has_an_invertible_radial_angular_read t p dt pos
 obtain ⟨dT,sT⟩:=tod6_the_true_three_regular_slots_preserve_radial_angular_surjectivity R p dR sR
 obtain ⟨bx,dj,ge⟩:=tod6_same_regular_graph_has_its_hyperbolic_immersion_germ R W w p same dw
 have dc:DifferentiableAt ℝ T p:=dT
 have sr:Surjective (fderiv ℝ T p):=sT
 have tr:=tod6_each_actual_regular_tangent_leg_lifts_through_an_equal_immersion_germ T Z (actualGraphTiltedRepackImmersion b) p dc sr dj ge
 apply c30rTod6_every_actual_base_unit_observer_normal_to_the_true_three_tangent_columns_of_a_positive_finite_filling_is_its_same_coordinate_observer_or_the_opposite
   Q X μ ν s b x bx lp sym det lor pressure m unit
 intro i
 obtain ⟨e,hit⟩:=tr (endUnitAxis i)
 exact (congrArg (fun v:E=>c30rGlobalBaseTensor Q s y m (J v)) hit).symm.trans (orth e)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_unit_normal_on_the_original_hyperbolic_comparison_sphere_is_the_same_registered_regular_observer_up_to_hand_without_even_supplying_its_regular_tangent_columns
