import C30RSeatEndsTheNormalizedCountedZeroGravityMaterialEndItselfHasTheGenuineEinsteinAndSourceFreeMaxwellHorizonScreenEquationsOnEveryOneOfItsOwnNativeAngularRoomsR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]

def originalChargedGaussianAngularWriter(j:ℝ→ℝ×C→M)(i:C)(z:E):M:=
 j (axisRead 1 z) (axisRead 0 z,(chartAt Ω i).symm (z 2,z 3))

def originalChargedGaussianWrittenRoom(δ:ℝ)(O:Set Ω):Set E:=
 actualSingleNullCollarRead ⁻¹' (Ioo (-δ) δ ×ˢ ((univ:Set ℝ) ×ˢ O))

/-- The original near-horizon fields in one honest angular coordinate room.
The radius may depend on the center; the chart is used for all physical
times and the same signed Gaussian exponential on overlaps. -/
structure OriginalNativeChargedHorizonRoom
 (H:ClassificationInput (M:=M) (S:=S))(j:ℝ→ℝ×C→M)(i:C) where
 O : Set Ω
 op : IsOpen O
 sub : O ⊆ (chartAt Ω i).target
 δ : ℝ
 w : ℝ
 d : ℝ
 positive : 0<w ∧ 0<d
 width : w≤δ
 ball : Metric.closedBall (chartAt Ω i i) d ⊆ O
 A : ActualSmoothNHWrittenData (originalChargedGaussianWrittenRoom δ O)
 equation : ∀x∈originalChargedGaussianWrittenRoom w (Metric.ball (chartAt Ω i i) d),
   EinsteinMaxwellAt A.metric A.field x ∧ (axisRead 1 x=0 → originalMaterialChargedHorizonEquations A x)
 physical : ∀(z:E), z∈originalChargedGaussianWrittenRoom δ O →
    PhysicalRegularAt (originalChargedGaussianAngularWriter j i) z
 jet : ∀(ε:ℕ→ℝ), (∀n,ε n∈Ioo (0:ℝ) 1)→Tendsto ε atTop (𝓝 0)→
  ∀x∈originalChargedGaussianWrittenRoom w (Metric.ball (chartAt Ω i i) d),
   (∀k l,ActualNHScalarSecondJetConvergence x
     (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) (restMassActualNativeSpacetimeTensorPull (originalChargedGaussianAngularWriter j i) H.g) y k l) (fun y=>A.metric y k l)) ∧
   (∀k l,ActualNHScalarFirstJetConvergence x
     (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) (restMassActualNativeSpacetimeTensorPull (originalChargedGaussianAngularWriter j i) H.F) y k l) (fun y=>A.field y k l))

/-- All the rooms of this indexed atlas come from the actual normalized 
reference for this counted component.  No independent choice of a second 
Gaussian, field, or charged solution is made. -/
theorem the_normalized_zero_gravity_reference_for_one_original_counted_component_supplies_its_whole_smooth_angular_atlas_of_genuine_charged_horizon_fields
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 Nonempty ((i:↥c.val)→OriginalNativeChargedHorizonRoom H j i):=by
 classical
 letI :ChartedSpace Ω ↥c.val:=ch
 intro Q j
 have room(i:↥c.val):Nonempty (OriginalNativeChargedHorizonRoom H j i):=by
   let e:=chartAt Ω i
   let X:=fun z:ℝ×(ℝ×Ω)=>j z.1 (z.2.1,e.symm z.2.2)
   obtain ⟨O,oo,bO,ot,δ,dp,field,all,_⟩:=model.1 i
   obtain ⟨A,al,ah₂,ah₃,ap,aq,ac,el,mag,w,wp,d,dd,bd,wd,em,jet⟩:=
     the_original_normalized_zero_gravity_material_end_owns_its_actual_Einstein_Maxwell_near_horizon_limit_and_all_of_its_true_metric_Hessians_and_electromagnetic_gradients H X T (orientedStationaryTime up T) δ tp dp O oo (e i) bO field all
   refine ⟨⟨O,oo,ot,δ,w,d,⟨wp,dd⟩,wd,bd,A,?_,?_,jet⟩⟩
   · intro z hz
     have orig:=em z hz
     refine ⟨orig,?_⟩
     intro ax
     apply A.actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations field.1.1 z
     · exact ⟨⟨(neg_le_neg wd).trans_lt hz.1.1,hz.1.2.trans_le wd⟩,mem_univ _,bd (Metric.ball_subset_closedBall hz.2.2)⟩
     · exact ax
     · exact orig.1
     · exact orig.2.2
   · intro z hz
     exact (field.1.2.2.2.1 z hz).1
 exact ⟨fun i=>Classical.choice (room i)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_normalized_zero_gravity_reference_for_one_original_counted_component_supplies_its_whole_smooth_angular_atlas_of_genuine_charged_horizon_fields
