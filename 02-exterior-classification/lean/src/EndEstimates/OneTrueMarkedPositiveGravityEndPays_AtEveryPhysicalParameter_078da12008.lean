import C30RTod6OneAndTheSameOriginalPositiveGravityWriterAndItsOneCanonicalSignedPhysicalMetricPayTheCompleteClosedParameterLorentzRoomAndNativeConvexJetChamberTogether
import C30RTod6AnActualPositiveHalfMaximalGraphAtEitherPhysicalEndpointAndInEitherOriginalNullRulerPaysItsOwnSignedBoundaryPressureAndWeakEquationWithoutAnySuppliedSeamNormalForm
import C30RTod6TheWholeClosedPhysicalIntervalAndEveryActualAngleOfEachPositiveGravityRimHaveOneRealComparisonCutAndOneEventualThresholdForTheirOriginalRecedingSpheres

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
local notation "I₀" => Icc (0:ℝ) 1
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- One entry actually suitable for compactness of the angular/parameter
cover. Its (unrelabelled) parameter centre, the physical metric, the four
observer bounds and the common signed spacetime domain are fixed *before*
any particular positive solution is passed in. -/
def c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry (Q H:ℝ→Cov2)(U:Opens E)(z:V)(μ ν:ℝ):Prop:=
 let B:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s)
 ∀(d k m:ℝ),0<d→0≤k→k<1→0<m→∀(L:NNReal)(c:ℝ),c∈I₀→
 ∀(t f g a:ℝ),0≤t→0≤f→0≤g→0≤a→
 ∃(W:Opens E)(A:C30RTod6OneClosedPhysicalRimRoom),actualAxisRepack.symm (0,z)∈W ∧
 c30rTod6MeasuredClosedPhysicalChart Q H μ ν U W ∧
 A.G=B ∧ A.U=I₀×ˢ(W:Set E) ∧ A.c=c ∧ A.z=z ∧ A.L=L ∧ A.slope=max (L:ℝ) k ∧
 A.boost=t ∧ A.factor=f ∧ A.gravity=g ∧ A.spin=a ∧
 ∃b>0,b<d ∧ A.d<b ∧
 ∀s∈I₀,∀v:V→ℝ,
 let D:=ball z b∩actualGraphFaceHalf
 let j:=actualGraphTiltedRepackImmersion v
 let p:=actualGraphVerticalPhysicalSlope v
 let n:=fun x=>stationaryGraphNormalCoord (B s) p (j x)
 ContDiffOn ℝ ∞ v D→
 (∀x∈D,‖fderiv ℝ v x‖≤(L:ℝ) ∧ m≤stationaryGraphPressure (B s) p (j x) ∧ |v x|≤k*x 0)→
 (∀x∈D,(∀w,chartB (B s) (j x) (n x) (fderiv ℝ j x w)=0) ∧ actualGraphImmersionMaximalGauge (B s) j n x=0)→
 ∃e:A.RealHalf,e.s=s ∧ EqOn e.b v D ∧ (∀q:V,q 0=0→e.b q=0)

private theorem entryOfItsOriginalGeometry
 (Q H:ℝ→Cov2)(U:Opens E)(z:V)(z0:z 0=0)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (wedge:C30RTod6ClosedRegularWedge Q H μ ν (actualAxisRepack.symm (0,z)) U)
 (native:c30rTod6NativeFullCoefficientChamber Q (actualAxisRepack.symm (0,z)) U)
 (reflection:∀s∈I₀,actualGraphFaceMetricPull (Q s)=Q s):
 c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q H U z μ ν:=by
 let B:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s)
 intro d k m dp kn kt mp₀ L c cc t f g a tp fp gp ap
 obtain ⟨W,here,data,b,bp,bd,r,rp,rb,price,pr,graphs⟩:=
   c30rTod6_the_lorentz_and_true_jet_rooms_of_the_same_physical_wedge_pay_the_actual_reflected_limit_its_entire_half_graph_directly_from_its_measured_positive_maximal_geometry Q H U z z0 μ ν mp np wedge native reflection d k m dp kn kt mp₀ L
 obtain ⟨domain,joint,room⟩:=data
 have pre:(fun q:ℝ×E=>(c30rTod6ClosedPhysicalClock q.1,q.2)) ⁻¹' (I₀×ˢ(W:Set E))=
    Prod.snd ⁻¹' (W:Set E):=by
   ext q
   change (c30rTod6ClosedPhysicalClock q.1 ∈ I₀ ∧ q.2∈W) ↔ q.2∈W
   exact ⟨And.right,fun h=>⟨c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock.2.1 q.1,h⟩⟩
 let A:C30RTod6OneClosedPhysicalRimRoom:={
   G:=B,U:=I₀×ˢ(W:Set E),openU:=by rw [pre];exact W.isOpen.preimage continuous_snd
   smooth:=by intro i j;rw [pre];exact joint i j
   det:=fun q h hh=>((room q.1 hh).2 q.2 h.2).1
   sym:=fun q h hh=>((room q.1 hh).2 q.2 h.2).2.2.2.1
   lor:=fun q h hh=>((room q.1 hh).2 q.2 h.2).2.2.2.2.1
   c:=c,cc:=cc,z:=z,seam:=z0,here:=⟨cc,here⟩
   time:=((room c cc).2 _ here).2.1
   d:=r,m:=price,slope:=max (L:ℝ) k,L:=L,radpos:=rp,pressure:=pr
   boost:=t,factor:=f,gravity:=g,spin:=a,boostnon:=tp,factornon:=fp,gravnon:=gp,spinnon:=ap}
 refine ⟨W,A,here,⟨domain,joint,room⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,b,bp,bd,rb,?_⟩
 exact graphs

private theorem theSpatialFootOfTheOriginalAngularCentre(y:Ω):
 let p:=c30rTod5LiftArmScreen y
 let z:V:=(actualAxisRepack p).2
 z 0=0 ∧ actualAxisRepack.symm (0,z)=p:=by
 intro p z
 have h:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have g:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 refine ⟨g,?_⟩
 have hp:(0,z)=actualAxisRepack p:=Prod.ext (by exact h.symm) rfl
 rw [hp,ContinuousLinearEquiv.symm_apply_apply]

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem c30rTod6_every_actual_ordinary_positive_gravity_mark_and_its_own_physical_sharp_family_produce_one_real_compactness_entry_and_its_same_signed_positive_maximal_limits_for_the_receding_rim
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V₀:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V₀ w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V₀ N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V₀ w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,∃W:OriginalCountedSignedSharpOrdinaryRoom Qe adm A,
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
 ∃U:Opens E,p∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀μ ν:ℝ,0<μ→0<ν→c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry
   (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)))
   (fun s=>restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Qe s)) U
   (actualAxisRepack p).2 μ ν:=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 obtain ⟨A,W,U,here,sub,reflect,parity,jet,measured⟩:=c30rTod6_a_single_original_ordinary_positive_gravity_writer_and_a_single_signed_sharp_metric_pay_both_the_temporal_open_room_and_full_native_pressure_at_every_physical_parameter_and_both_null_units adm Qe qa qb qψ R c up T tp D ch u V₀ N κ kp model i
 refine ⟨A,W,U,here,sub,reflect,?_⟩
 intro μ ν mp np
 obtain ⟨seam,spot⟩:=theSpatialFootOfTheOriginalAngularCentre ((chartAt Ω i) i)
 apply entryOfItsOriginalGeometry _ _ U _ seam μ ν mp np
 · rw [spot];exact measured μ ν mp np
 · rw [spot];exact jet
 · exact parity

theorem c30rTod6_every_actual_fully_or_partly_attained_mixed_positive_gravity_mark_produces_the_same_closed_physical_compactness_entry_with_its_true_positive_maximal_limits
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe adm A)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (G (q,y))=G ((a*q.1,q.2/a),y))
:
 let x:=c30rTod5LiftArmScreen (A.θ i)
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆W.O ∧ MapsTo actualFaceReflectLinear U U ∧
 ∀μ ν:ℝ,0<μ→0<ν→c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry
   (fun s=>originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric (W.g s)))
   (fun s=>restMassActualNativeSpacetimeTensorPull A.X (c30rGlobalSharpTensor Qe s)) U
   (actualAxisRepack x).2 μ ν:=by
 classical
 intro p
 obtain ⟨U,here,sub,reflect,parity,jet,measured⟩:=c30rTod6_the_same_actual_mixed_return_gives_its_one_signed_physical_metric_both_the_temporal_open_room_and_native_positive_jet_room_at_all_physical_parameters_without_a_second_angular_chart H G adm Qe κ T a d gt dp i A W ret
 refine ⟨U,here,sub,reflect,?_⟩
 intro μ ν mp np
 obtain ⟨seam,spot⟩:=theSpatialFootOfTheOriginalAngularCentre (A.θ i)
 apply entryOfItsOriginalGeometry _ _ U _ seam μ ν mp np
 · rw [spot];exact measured μ ν mp np
 · rw [spot];exact jet
 · exact parity

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_actual_ordinary_positive_gravity_mark_and_its_own_physical_sharp_family_produce_one_real_compactness_entry_and_its_same_signed_positive_maximal_limits_for_the_receding_rim
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_actual_fully_or_partly_attained_mixed_positive_gravity_mark_produces_the_same_closed_physical_compactness_entry_with_its_true_positive_maximal_limits
