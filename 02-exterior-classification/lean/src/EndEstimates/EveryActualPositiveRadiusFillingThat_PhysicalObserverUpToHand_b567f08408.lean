import C30RTod6OneActualObserverFromTheTrueHyperbolicFillingReadsTheRegularCutAnchorFromItsOwnTangentPlaneWithoutGivingThreeNewChartColumns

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

private theorem tod6_actual_positive_implicit_graph_has_the_two_null_derivative_reads
 (t v:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p)(dv:DifferentiableAt ℝ v (c30rTod6MovingTrueRindlerSpace t p))
 (same:(v∘c30rTod6MovingTrueRindlerSpace t)=ᶠ[𝓝 p]c30rTod6MovingTrueRindlerTime t):
 ∀e:P,fderiv ℝ v (c30rTod6MovingTrueRindlerSpace t p)
   (e.1*Real.cosh (t p)+p.1*Real.sinh (t p)*(fderiv ℝ t p e),e.2)=
   e.1*Real.sinh (t p)+p.1*Real.cosh (t p)*(fderiv ℝ t p e):=by
 let fr:P→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ Ω
 let fa:P→L[ℝ]Ω:=ContinuousLinearMap.snd ℝ ℝ Ω
 let X:P→ℝ:=fun q=>q.1*Real.cosh (t q)
 let T:=c30rTod6MovingTrueRindlerTime t
 let R:=c30rTod6MovingTrueRindlerSpace t
 let dx:P→L[ℝ]ℝ:=fr p • Real.sinh (t p) • fderiv ℝ t p + Real.cosh (t p) • fr
 let dh:P→L[ℝ]ℝ:=fr p • Real.cosh (t p) • fderiv ℝ t p + Real.sinh (t p) • fr
 have xc:HasFDerivAt X dx p:=fr.hasFDerivAt.mul ((Real.hasDerivAt_cosh (t p)).comp_hasFDerivAt p dt.hasFDerivAt)
 have hc:HasFDerivAt T dh p:=fr.hasFDerivAt.mul ((Real.hasDerivAt_sinh (t p)).comp_hasFDerivAt p dt.hasFDerivAt)
 have rc:HasFDerivAt R (dx.prod fa) p:=xc.prodMk fa.hasFDerivAt
 have lhs:=dv.hasFDerivAt.comp p rc
 have eq:(fderiv ℝ v (R p)).comp (dx.prod fa)=dh:=lhs.unique (hc.congr_of_eventuallyEq same)
 intro e
 have read:=congrArg (fun u:P→L[ℝ]ℝ=>u e) eq
 change (fderiv ℝ v (R p)) (dx e,fa e)=dh e at read
 simpa [dx,dh,fr,fa,mul_comm,mul_assoc,mul_left_comm,add_comm] using read


private theorem tod6_same_actual_positive_graph_has_an_invertible_radial_angular_read
 (t w:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p)(dw:DifferentiableAt ℝ w (c30rTod6MovingTrueRindlerSpace t p))
 (same:(w∘c30rTod6MovingTrueRindlerSpace t)=ᶠ[𝓝 p]c30rTod6MovingTrueRindlerTime t):
 DifferentiableAt ℝ (c30rTod6MovingTrueRindlerSpace t) p ∧ Surjective (fderiv ℝ (c30rTod6MovingTrueRindlerSpace t) p):=by
 let fr:P→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ Ω
 let f:P→ℝ:=fun q=>q.1*Real.cosh (t q)
 let c:=Real.cosh (t p)
 let s:=Real.sinh (t p)
 let e:P:=(1,0)
 let a:=fderiv ℝ t p e
 let A:=c+p.1*s*a
 let B:=s+p.1*c*a
 let dx:P→L[ℝ]ℝ:=fr p • Real.sinh (t p) • fderiv ℝ t p + Real.cosh (t p) • fr
 have xc:HasFDerivAt f dx p:=fr.hasFDerivAt.mul ((Real.hasDerivAt_cosh (t p)).comp_hasFDerivAt p dt.hasFDerivAt)
 have cast:fderiv ℝ f p e=A:=by
   rw [xc.fderiv]
   simp [dx,fr,e,A,a,s,c,ContinuousLinearMap.smul_apply,mul_assoc,mul_comm,mul_left_comm,add_comm]
 let d:=fderiv ℝ w (c30rTod6MovingTrueRindlerSpace t p)
 have read:d (A,0)=B:=by
   have h:=tod6_actual_positive_implicit_graph_has_the_two_null_derivative_reads t w p dt dw same e
   change d (1*c+p.1*s*a,0)=1*s+p.1*c*a at h
   simpa only [one_mul] using h
 have nn:A≠0:=by
   intro bad
   have nul:d (A,0)=0:=by rw [bad];exact map_zero d
   have nz:B=0:=read.symm.trans nul
   have ident:c^2-s^2=1:=by
     dsimp only [c,s];rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
     field_simp [Real.exp_ne_zero] <;> ring
   have contra:(0:ℝ)=1:=calc
    0=c*A-s*B:=by rw [bad,nz];ring
    _=c^2-s^2:=by dsimp only [A,B];ring
    _=1:=ident
   exact zero_ne_one contra
 have non:fderiv ℝ f p (1,0)≠0:=cast.trans_ne nn
 change DifferentiableAt ℝ (fun q:P=>(f q,q.2)) p ∧ Surjective (fderiv ℝ (fun q:P=>(f q,q.2)) p)
 exact tod6_surjectivity_of_the_true_radial_angular_derivative f p xc.differentiableAt non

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
columns of its actual hyperbolic parametrization. The measured differentiable germ of the same positive roof forces its own
nonzero radial Jacobian by the hyperbolic two-column identity and transports
these columns onto the three actual regular tangent axes. There is no input
normal, equality of planes, or registration in *regular* coordinates. -/
theorem c30rTod6_an_actual_positive_radius_filling_unit_normal_is_the_same_regular_observer_up_to_its_original_hand_from_the_observed_local_height_germ_alone_without_a_second_meridian_jacobian_assumption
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
 0<p.1→
 0<c30rGlobalL Q s y→(G z).transpose=G z→IsUnit (G z).det→
 (∃A:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (A u) (A v))→
 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope b) z→
 ∀m:TVec y,c30rGlobalBaseTensor Q s y m m= -1→
 (∀e:P,c30rGlobalBaseTensor Q s y m (J (fderiv ℝ Z p e))=0)→
 (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=o ∨
 (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver o:=by
 intro R W Y C T Z b x z F y J G o same dw _hp lp sym det lor pressure m unit orth
 obtain ⟨dR,sR⟩:=tod6_same_actual_positive_graph_has_an_invertible_radial_angular_read t w p dt dw same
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
#print axioms EMClassification.C30RSeatEnds.c30rTod6_an_actual_positive_radius_filling_unit_normal_is_the_same_regular_observer_up_to_its_original_hand_from_the_observed_local_height_germ_alone_without_a_second_meridian_jacobian_assumption
