import C30RTod6TheOneGenuinePositiveSignedSpacetimeChamberAndAllOfItsNativePDEDataCanBeRestrictedToTheActualOpenPhysicalPriceRoomBeforeSelectingAnyFilling
import C30RTod6EachOriginalOrdinaryOrMixedPositiveMaterialEndBoundsTheActualStationaryBoostAndErnstBaseLapsePriceOnOneOpenRoomForAllItsTrueMeridianRulers
import C30RTod6TheSameReflectedFiniteLimitAndItsActualMovingRoofSamplesPopulateThePhysicalRimExtractionItselfWithoutRegisteringAnotherObserverNormalOrPressureLimit
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₀"=>Icc (0:ℝ) 1
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

def c30rTod6TheTruePhysicalEndHasAllFixedSectorInputsOnItsOwnFoot
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(Omega:Opens E)
 (y:Ω)(κ σ:ℝ)(angular:ℝ×Ω→Ω):Prop:=
 let Q:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
 let rawPhys:=fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
 ∃(raw:Opens E)(fb ab:ℝ),c30rTod5LiftArmScreen y∈raw ∧ (raw:Set E)⊆Omega ∧ 0≤fb ∧ 0≤ab ∧
 C30RTod6TruePositiveErnstAndVelocityRoom Qe X g₁ raw ∧
 (∀μ ν:ℝ,0<μ→0<ν→c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q rawPhys raw (c30rTod6ActualRegularAngularPoint (0,y)) μ ν) ∧
 (∀s∈I₀,EqOn (Q s) (rawPhys s) (c30rTod6GenuineTwoOpenPositiveAxes raw)) ∧
 (∀s∈I₀,EqOn (g s) (rawPhys s) (c30rTod6GenuineTwoOpenPositiveAxes raw)) ∧
 (∀s∈I₀,∀p∈raw,∀i j:Ix4,ContDiffAt ℝ ∞ (fun b:ℝ×E=>g b.1 b.2 i j) (s,p)) ∧
 (∀s∈I₀,∀p∈c30rTod6GenuineTwoOpenPositiveAxes raw,0<c30rGlobalL Qe s (X p) ∧ (c30rGlobalL Qe s (X p))^(1/3:ℝ)≤fb) ∧
 ∀μ ν:ℝ,∀z:E,c30rTod6PhysicalNullRelabel μ ν z∈c30rTod6GenuineTwoOpenPositiveAxes raw→
 ContinuousAt (c30rTod6OriginalMaterialAngularVelocityIF angular) z ∧
 ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (c30rTod6OriginalMaterialAngularVelocityIF angular z)‖≤ab ∧
 mfderiv STModel STModel X (c30rTod6PhysicalNullRelabel μ ν z)
  (c30rTod6PhysicalNullRelabel μ ν (c30rTod6TrueRegularBoostField (σ*κ) (c30rTod6OriginalMaterialAngularVelocityIF angular z) z))=H.T (X (c30rTod6PhysicalNullRelabel μ ν z))

private theorem trueRawPointAndRegularFootIH(y:Ω):
 actualAxisRepack.symm (0,c30rTod6ActualRegularAngularPoint (0,y))=c30rTod5LiftArmScreen y:=by
 let v:=c30rTod6ActualRegularAngularPoint (0,y)
 obtain ⟨top,sp⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),v)
 apply PiLp.ext;intro i;fin_cases i
 · simpa [v,c30rTod5LiftArmScreen,eAxis] using top
 · simpa [v,c30rTod5LiftArmScreen,eAxis,c30rTod6ActualRegularAngularPoint,endUnitAxis] using sp 0
 · simpa [v,c30rTod5LiftArmScreen,eAxis,c30rTod6ActualRegularAngularPoint,endUnitAxis] using sp 1
 · simpa [v,c30rTod5LiftArmScreen,eAxis,c30rTod6ActualRegularAngularPoint,endUnitAxis] using sp 2

private theorem trueSignatureOnTheOpenPhysicalQuadrantIH
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:Cov2)(s:ℝ)(z:E)(za:0<z 0)(zb:0<z 1)
 (same:g z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z):
 originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric g) z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z:=by
 have zr:0<actualGraphNormalRadius z:=by unfold actualGraphNormalRadius;exact Real.sqrt_pos.2 (add_pos (sq_pos_of_pos za) (sq_pos_of_pos zb))
 have first:=actualFaceNullBlendedMetric_same_closed_wedge g z za.le zb.le (fun no=>(ne_of_gt zr no).elim)
 have sym:(g z).transpose=g z:=by
   rw [same]
   ext i j
   let v:=mfderiv STModel STModel X z (eAxis i)
   let w:=mfderiv STModel STModel X z (eAxis j)
   change c30rGlobalSharpTensor Qe s (X z) w v=c30rGlobalSharpTensor Qe s (X z) v w
   rw [c30rGlobalSharpEval,c30rGlobalSharpEval,H.norm_original_g_is_symmetric_at_physical_tangents (X z) w v]
   ring
 rw [←same]
 ext i j
 change ((actualFaceNullBlendedMetric g z) i j+(actualFaceNullBlendedMetric g z) j i)/2=g z i j
 have v:g z j i=g z i j:=congrArg (fun a:Matrix Ix4 Ix4 ℝ=>a i j) sym
 rw [first,v];ring

/-- All prices, the original metric values and the signed reflection/compactness entry come from the same physical side and fixed original angular foot, for the whole closed deformation parameter interval. -/
theorem c30rTod6_the_same_signed_native_coefficients_and_the_true_positive_original_metric_pay_their_complete_physical_rim_sector_on_the_common_real_Killing_and_Ernst_neighbourhood
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(Omega U Price:Opens E)
 (y:Ω)(κ σ:ℝ)(angular:ℝ×Ω→Ω)
 (price:c30rTod6OriginalEndPaysOneLocalKillingAndErnstPrice Qe X (c30rTod5LiftArmScreen y) Price κ σ angular)
 (here:c30rTod5LiftArmScreen y∈U)(sub:(U:Set E)⊆Omega)
 (recv:∃O:Opens E,c30rTod5LiftArmScreen y∈O ∧ C30RTod6TruePositiveErnstAndVelocityRoom Qe X g₁ O)
 (joint:∀s∈I₀,∀p∈Omega,∀i j:Ix4,ContDiffAt ℝ ∞ (fun b:ℝ×E=>g b.1 b.2 i j) (s,p))
 (phys:∀s∈I₀,∀z∈Omega,0<z 0→0<z 1→g s z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z):
 let Q:=fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (g s))
 let H₀:=fun s=>restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
 (∀s∈I₀,actualGraphFaceMetricPull (Q s)=Q s)→
 c30rTod6NativeFullCoefficientChamber Q (c30rTod5LiftArmScreen y) U→
 (∀μ ν:ℝ,0<μ→0<ν→C30RTod6ClosedRegularWedge Q H₀ μ ν (c30rTod5LiftArmScreen y) U)→
 c30rTod6TheTruePhysicalEndHasAllFixedSectorInputsOnItsOwnFoot Qe X g g₁ Omega y κ σ angular:=by
 intro Q H₀ refl native wedge
 obtain ⟨O₁,po,root⟩:=recv
 obtain ⟨A,fb,ab,pa,_subP,fp,ap,fac,vel⟩:=price
 let R:Opens E:=U⊓O₁⊓A
 have rawSub:(R:Set E)⊆Omega:=fun z hz=>sub hz.1.1
 have genuine:(c30rTod6GenuineTwoOpenPositiveAxes R:Set E)⊆c30rTod6GenuineTwoOpenPositiveAxes O₁:=fun z hz=>⟨hz.1.1.2,hz.2⟩
 have priced:(c30rTod6GenuineTwoOpenPositiveAxes R:Set E)⊆c30rTod6GenuineTwoOpenPositiveAxes A:=fun z hz=>⟨hz.1.2,hz.2⟩
 obtain ⟨v,data,gs,vs,e,b,t⟩:=root
 have own:C30RTod6TruePositiveErnstAndVelocityRoom Qe X g₁ R:=
  ⟨v,fun z hz=>data z (genuine hz),fun i j=>(gs i j).mono genuine,vs.mono (fun z hz=>hz.1.2),e.mono genuine,b.mono genuine,t.mono genuine⟩
 have hereR:c30rTod5LiftArmScreen y∈R:=⟨⟨here,po⟩,pa⟩
 refine ⟨R,fb,ab,hereR,rawSub,fp,ap,own,?_,?_,?_,?_,?_,?_⟩
 · intro μ ν mp np
   let z:=c30rTod6ActualRegularAngularPoint (0,y)
   have z0:z 0=0:=by simp [z,c30rTod6ActualRegularAngularPoint,endUnitAxis]
   have zz:actualAxisRepack.symm (0,z)=c30rTod5LiftArmScreen y:=trueRawPointAndRegularFootIH y
   apply c30rTod6_the_same_actual_signed_finite_end_metric_keeps_its_complete_closed_parameter_compactness_entry_after_restricting_to_any_true_open_physical_price_neighbourhood Q H₀ U R z z0 μ ν mp np
   · rw [zz];exact hereR
   · rw [zz];exact wedge _ _ mp np
   · rw [zz];exact native
   · exact refl
 · intro s ss z hz;exact trueSignatureOnTheOpenPhysicalQuadrantIH Qe X (g s) s z hz.2.1 hz.2.2 (phys s ss z (rawSub hz.1) hz.2.1 hz.2.2)
 · intro s ss z hz;exact phys s ss z (rawSub hz.1) hz.2.1 hz.2.2
 · intro s ss z hz;exact joint s ss z (rawSub hz)
 · intro s ss z hz;exact fac s ss z (priced hz)
 · intro μ ν z hz;exact vel μ ν z (priced hz)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_signed_native_coefficients_and_the_true_positive_original_metric_pay_their_complete_physical_rim_sector_on_the_common_real_Killing_and_Ernst_neighbourhood
