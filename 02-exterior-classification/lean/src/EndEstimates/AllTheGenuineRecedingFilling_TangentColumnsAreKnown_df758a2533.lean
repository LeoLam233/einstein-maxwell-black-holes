import C30RTod6TheActualSignedClosedComparisonRoomAndASingleGenuinePositiveLimitingPressureSupplyAllLatePhysicalFillingConesAndAllOriginalUnitObserverReadsAtTheSameCut
import C30RTod6EveryActualPositiveRadiusFillingThatHasItsOwnLocalRegularGraphGermAlreadyHasAFullRadialJacobianForIdentifyingItsUniqueOriginalPhysicalObserverUpToHand
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private theorem c30rTod6_the_original_three_slot_linear_readerCT(p:P):
 c30rTod6ActualRegularAngularSlots (c30rTod6ActualRegularAngularPoint p)=p:=by
 change ((c30rTod6ActualRegularAngularPoint p) 0, (c30rTod6ActualRegularAngularPoint p) 1, (c30rTod6ActualRegularAngularPoint p) 2)=p
 ext <;> simp [c30rTod6ActualRegularAngularPoint,endUnitAxis]

private theorem c30rTod6_the_original_first_slope_after_the_linear_readerCT (w:P→ℝ)(p:P)(i:Ix3)
 (dw:DifferentiableAt ℝ w p):
 let C:=c30rTod6ActualRegularAngularSlots
 let x:=c30rTod6ActualRegularAngularPoint p
 let v:=w∘C
 let z:=actualAxisRepack.symm (w p,x)
 actualGraphVerticalPhysicalSlope v z i=fderiv ℝ w p (C (endUnitAxis i)):=by
 intro C x v z
 have inv:C x=p:=c30rTod6_the_original_three_slot_linear_readerCT p
 have ds:DifferentiableAt ℝ w (C x):=by rw [inv];exact dw
 have dv:fderiv ℝ v x=(fderiv ℝ w (C x)).comp C:=(ds.hasFDerivAt.comp x C.hasFDerivAt).fderiv
 change (actualGraphFullJetDisplay v (actualAxisRepack (actualAxisRepack.symm (w p,x))).2).2.2 i=_
 rw [ContinuousLinearEquiv.apply_symm_apply,actualGraph_same_regraph_actual_slope_in_Appendix_axis,dv,inv];rfl


private theorem oneSameHyperbolicFillingObserver
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν s:ℝ)(t w:P→ℝ)(p:P)(dt:DifferentiableAt ℝ t p):
 let R:=c30rTod6MovingTrueRindlerSpace t
 let W:=c30rTod6MovingTrueRindlerTime t
 let Y:=c30rTod6ActualRegularAngularPoint
 let C:=c30rTod6ActualRegularAngularSlots
 let Z:=fun a:P=>actualAxisRepack.symm (W a,Y (R a))
 let z:=actualAxisRepack.symm (w (R p),Y (R p))
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let y:=X (F (Z p))
 let J:E→L[ℝ]TVec y:=(mfderiv NativeSpaceTimeModel STModel X (F (Z p))).comp F
 let G:=c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s
 let PN:=actualGraphVerticalPhysicalSlope (w∘C)
 (w∘R)=ᶠ[𝓝 p]W→DifferentiableAt ℝ w (R p)→0<p.1→
 0<c30rGlobalL Q s (X (F z))→(G z).transpose=G z→IsUnit (G z).det→
 (∃L:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (L u) (L v))→
 0<stationaryGraphPressure G PN z→
 ∀m:TVec y,c30rGlobalBaseTensor Q s y m m= -1→(∀d:P,c30rGlobalBaseTensor Q s y m (J (fderiv ℝ Z p d))=0)→
 let o:=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν s z PN
 (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=o ∨ (⟨s,y,m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver o:=by
 intro R W Y C Z z F y J G PN eq dw positive lp sym det lor pr
 let x:=Y (R p)
 let b:=w∘C
 let z₁:=actualGraphTiltedRepackImmersion b x
 have inv:C x=R p:=c30rTod6_the_original_three_slot_linear_readerCT _
 have zz:z₁=z:=by change actualAxisRepack.symm (w (C x),x)=actualAxisRepack.symm (w (R p),x);rw [inv]
 have orig:Z p=z:=by change actualAxisRepack.symm (W p,x)=actualAxisRepack.symm (w (R p),x);rw [show w (R p)=W p from eq.self_of_nhds]
 have atPoint:=c30rTod6_an_actual_positive_radius_filling_unit_normal_is_the_same_regular_observer_up_to_its_original_hand_from_the_observed_local_height_germ_alone_without_a_second_meridian_jacobian_assumption Q X μ ν s t w p dt eq dw positive
 change (0<c30rGlobalL Q s (X (F z₁))) → (G z₁).transpose=G z₁ → IsUnit (G z₁).det →
   (∃L:E≃L[ℝ]E,∀u v,chartB G z₁ u v=graphMinkowskiPair (L u) (L v)) →
   0<stationaryGraphPressure G PN z₁ →
   ∀m:TVec (X (F z₁)),c30rGlobalBaseTensor Q s (X (F z₁)) m m= -1 →
   (∀d:P,c30rGlobalBaseTensor Q s (X (F z₁)) m (((mfderiv NativeSpaceTimeModel STModel X (F z₁)).comp F) (fderiv ℝ Z p d))=0) →
   (⟨s,X (F z₁),m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν s z₁ PN ∨
   (⟨s,X (F z₁),m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver (c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν s z₁ PN) at atPoint
 rw [zz] at atPoint
 dsimp only [J,y]
 rw [orig]
 exact atPoint lp sym det lor pr

/-- Compare against any actual unit normal on the three tangent columns
of the original hypersurface, at its original point X(F(Z_t p)).
The regular observer and the original one may have opposite hands. Their
events and their absolute physical stationary lapse are identical; no
matching of normals, radial Jacobians, or pressure of the approximants
is supplied. -/
theorem c30rTod6_every_actual_unit_normal_to_the_three_columns_of_the_original_receding_fillings_at_their_own_hyperbolic_events_matches_the_registered_fixed_positive_cut_observer_up_to_its_time_hand
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(μ ν:ℝ)(K raw:ℝ→Cov2)(O W:Opens E)
 (room:c30rTod6MeasuredClosedPhysicalChart K (fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s)) μ ν O W)
 (s:ℕ→ℝ)(s₀:ℝ)(t w:ℕ→P→ℝ)(q:ℕ→P)(r:P)(w₀:P→ℝ)
 (sc:Tendsto s atTop (𝓝 s₀))(ss:s₀∈Icc (0:ℝ) 1)(se:∀ᶠ j in atTop,s j∈Icc (0:ℝ) 1)
 (smooth:∀u∈Icc (0:ℝ) 1,∀v∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>raw p.1 p.2 i j) (u,v))
 (source:∀u∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→ raw u v=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q u) v)
 (factor:∀u∈Icc (0:ℝ) 1,∀v∈O,0<v 0→0<v 1→0<c30rGlobalL Q u (X v)):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let C:=c30rTod6ActualRegularAngularSlots
 let Y:=c30rTod6ActualRegularAngularPoint
 let R:=fun j=>c30rTod6MovingTrueRindlerSpace (t j) (q j)
 let z:=actualAxisRepack.symm (w₀ r,Y r)
 let Z:=fun j=>actualAxisRepack.symm (w j (R j),Y (R j))
 let I:=fun (j:ℕ)(a:P)=>actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime (t j) a,Y (c30rTod6MovingTrueRindlerSpace (t j) a))
 let y:=fun j=>X (F (I j (q j)))
 let J:=fun j=>(mfderiv NativeSpaceTimeModel STModel X (F (I j (q j)))).comp F
 let Pn:=fun j=>actualGraphVerticalPhysicalSlope (w j∘C)
 let P₀:=actualGraphVerticalPhysicalSlope (w₀∘C)
 Tendsto R atTop (𝓝 r)→Tendsto (fun j=>w j (R j)) atTop (𝓝 (w₀ r))→
 (∀k:P,Tendsto (fun j=>fderiv ℝ (w j) (R j) k) atTop (𝓝 (fderiv ℝ w₀ r k)))→DifferentiableAt ℝ w₀ r→
 (∀ᶠ j in atTop,0<(q j).1 ∧ DifferentiableAt ℝ (t j) (q j) ∧ DifferentiableAt ℝ (w j) (R j) ∧
   ((w j)∘c30rTod6MovingTrueRindlerSpace (t j))=ᶠ[𝓝 (q j)]c30rTod6MovingTrueRindlerTime (t j))→
 z∈W→0<F z 0→0<F z 1→0<stationaryGraphPressure (c30rTod6FinitePhysicalRegularSharpFamily Q X μ ν s₀) P₀ z→
 ∀ᶠ j in atTop,∀m:TVec (y j),c30rGlobalBaseTensor Q (s j) (y j) m m= -1 →
  (∀k:P,c30rGlobalBaseTensor Q (s j) (y j) m (J j (fderiv ℝ (I j) (q j) k))=0)→
  let o:=c30rTod6RimObserverWrittenByItsTrueFiniteGraph Q X μ ν (s j) (Z j) (Pn j)
  (⟨s j,y j,m⟩:C30RTod6OnePhysicalRimObservation M)=o ∨ (⟨s j,y j,m⟩:C30RTod6OnePhysicalRimObservation M)=c30rTod6FlipTheSameRimObserver o:=by
 intro F C Y R z Z I y J Pn P₀ points height first dw valid inside A B floor
 have yc:Continuous Y:=((continuous_fst.smul continuous_const).add ((continuous_fst.comp continuous_snd).smul continuous_const)).add ((continuous_snd.comp continuous_snd).smul continuous_const)
 have zc:Tendsto Z atTop (𝓝 z):=actualAxisRepack.symm.continuous.continuousAt.tendsto.comp (height.prodMk_nhds (yc.continuousAt.tendsto.comp points))
 have jet(i:Ix3):Tendsto (fun j=>Pn j (Z j) i) atTop (𝓝 (P₀ z i)):=by
   have atlim:P₀ z i=fderiv ℝ w₀ r (C (endUnitAxis i)):=c30rTod6_the_original_first_slope_after_the_linear_readerCT w₀ r i dw
   rw [atlim]
   apply (first (C (endUnitAxis i))).congr'
   filter_upwards [valid] with j h
   exact (c30rTod6_the_original_first_slope_after_the_linear_readerCT (w j) (R j) i h.2.2.1).symm
 have rooms:=c30rTod6_at_a_real_fixed_positive_cut_the_actual_closed_chart_and_limit_jet_make_every_late_original_filling_observer_admissible_in_its_own_physical_sharp_metric Q X μ ν K raw O W room s s₀ Z z Pn P₀ sc zc ss se jet smooth source factor inside A B floor
 filter_upwards [valid,rooms] with j h rr
 exact oneSameHyperbolicFillingObserver Q X μ ν (s j) (t j) (w j) (q j) h.2.1 h.2.2.2 h.2.2.1 h.1 rr.1 rr.2.1 rr.2.2.1 rr.2.2.2.1 rr.2.2.2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_actual_unit_normal_to_the_three_columns_of_the_original_receding_fillings_at_their_own_hyperbolic_events_matches_the_registered_fixed_positive_cut_observer_up_to_its_time_hand
