import C30RSeatEndsTheEightFieldsProducedByTheSameDegenerateOriginalCountedMaterialArmSatisfyTheActualFullEinsteinMaxwellNearHorizonSystemAsItsOwnMetricAndFieldLimitR4
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- The actual equations (C30R, eq:horizon-eqs); all quantities in this
predicate are computed from the named metric and Faraday coefficients. -/
def originalMaterialChargedHorizonEquations {W:Set SpaceTimeModel}
 (A:ActualSmoothNHWrittenData W)(x:SpaceTimeModel):Prop:=
 let Q:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ x
 let h:=fun j=>actualNHScreenOneForm A.h₁ A.h₂ j x
 let dψ:=fun j=>chartPartial A.ψ x (actualNHScreenIx j)
 let dβ:=fun j=>chartPartial (actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ) x (actualNHScreenIx j)
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ x
 (∀i j,actualNHNativeScreenRicci A.a A.b A.c x i j=h i*h j/2-
 actualNHScreenSymmetricCovDerivative A.h₁ A.h₂ A.a A.b A.c x i j+Q*actualNHScreenCov A.a A.b A.c x i j) ∧
 (A.ellV x=actualNHScreenNormSquared A.h₁ A.h₂ A.a A.b A.c x/2-
 actualNHScreenDivergenceRaisedH A.h₁ A.h₂ A.a A.b A.c x/2-Q) ∧
 actualNHScreenPhysicalHodge A.a A.b A.c x (dβ-β • h)=dψ-A.ψ x • h

def originalGaussianMaterialOwnsChargedScreenEquations
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)
 (δ:ℝ)(O:Set (ℝ×ℝ))(b:ℝ×ℝ):Prop:=
 let K:=actualSingleNullCollarRead;let Y:=X∘K
 let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
 let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
 let L:=actualNHReferenceRadialScaleCL 0
 ∃A:ActualSmoothNHWrittenData W,
 A.ellV=(gncActualNormalizedRadialQuotient (fun z=>f z+2*0)) ∘ L ∧
 A.h₁=(gncActualNormalizedRadialQuotient (fun z=>g z 0 2)) ∘ L ∧
 A.h₂=(gncActualNormalizedRadialQuotient (fun z=>g z 0 3)) ∘ L ∧
 A.a=(fun z=>g z 2 2) ∘ L ∧ A.b=(fun z=>g z 2 3) ∘ L ∧ A.c=(fun z=>g z 3 3) ∘ L ∧
 A.ψ= -((fun z=>F z 0 1) ∘ L) ∧ A.ζ=(fun z=>F z 2 3) ∘ L ∧
 ∃w>0,∃d>0,Metric.closedBall b d⊆O ∧ w≤δ ∧
 ∀x:SpaceTimeModel,(K x).1∈Ioo (-w) w→(K x).2.2∈Metric.ball b d→
 EinsteinMaxwellAt A.metric A.field x ∧ (axisRead 1 x = 0 → originalMaterialChargedHorizonEquations A x)

theorem every_native_angle_of_the_same_counted_degenerate_original_material_writer_owns_the_three_true_horizon_equations_of_its_limiting_eight_fields
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀y:↥c.val,let e:=chartAt (ℝ×ℝ) y
   let X:=fun z:ℝ×(ℝ×(ℝ×ℝ))=>J z.1 (z.2.1,e.symm z.2.2)
   ∃O:Set (ℝ×ℝ),IsOpen O ∧ e y∈O ∧ O⊆e.target ∧ ∃δ>0,originalGaussianMaterialOwnsChargedScreenEquations H X δ O (e y):=by
 letI :ChartedSpace (ℝ×ℝ) ↥c.val:=ch
 intro Q J y e X
 obtain ⟨O,oo,bO,ot,δ,dp,field,jets,_⟩:=model.1 y
 refine ⟨O,oo,bO,ot,δ,dp,?_⟩
 obtain ⟨A,al,ah₂,ah₃,ap,aq,ac,el,mag,w,wp,d,dd,bd,wd,em,_⟩:=
   the_original_normalized_zero_gravity_material_end_owns_its_actual_Einstein_Maxwell_near_horizon_limit_and_all_of_its_true_metric_Hessians_and_electromagnetic_gradients H X T (orientedStationaryTime up T) δ tp dp O oo (e y) bO field jets
 refine ⟨A,al,ah₂,ah₃,ap,aq,ac,el,mag,w,wp,d,dd,bd,wd,?_⟩
 intro x hx a
 have orig:=em x ⟨hx,mem_univ _,a⟩
 refine ⟨orig,?_⟩
 intro ax
 have old:=field.1.1
 apply A.actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations old x
 · exact ⟨⟨(neg_le_neg wd).trans_lt hx.1,hx.2.trans_le wd⟩,mem_univ _,bd (Metric.ball_subset_closedBall a)⟩
 · exact ax
 · exact orig.1
 · exact orig.2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_native_angle_of_the_same_counted_degenerate_original_material_writer_owns_the_three_true_horizon_equations_of_its_limiting_eight_fields
