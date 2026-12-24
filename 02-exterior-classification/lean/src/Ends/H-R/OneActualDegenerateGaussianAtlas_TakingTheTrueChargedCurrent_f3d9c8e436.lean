import C30RSeatEndsTheNativeChargedHorizonRoomsOfOneCountedZeroGravityEndRetainThePhysicalPositiveScreenAndTheirOriginalElectricAndMagneticReadingsInThatSameAtlasR2
import C30RSeatEndsTheActualChargedAngularMetricAndTheOneDensityGradientDetermineTheirSingleIntrinsicDriftVectorAndItsNormOnEveryPhysicalGaussianOverlap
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

def originalHorizonDataDependOnTheSameActualAngularPlane {O:Set E}(A:ActualSmoothNHWrittenData O):Prop:=
 let L:=chargedGaussianAngleInjection;let π:=chargedGaussianAngleProjection
 ∀z:E,let y:=L (π z)
 A.ellV z=A.ellV y ∧ A.h₁ z=A.h₁ y ∧ A.h₂ z=A.h₂ y ∧
 A.a z=A.a y ∧ A.b z=A.b y ∧ A.c z=A.c y ∧ A.ψ z=A.ψ y ∧ A.ζ z=A.ζ y

theorem the_counted_degenerate_reference_supplies_one_angular_only_eight_field_atlas_with_its_same_positive_screen_and_both_original_maxwell_observables
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∃A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A:=by
 classical
 letI :ChartedSpace Ω ↥c.val:=ch
 intro Q j
 have room(i:↥c.val):∃A:OriginalNativeChargedHorizonRoom H j i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen A ∧ originalHorizonDataDependOnTheSameActualAngularPlane A.A:=by
   let e:=chartAt Ω i
   let X:=fun z:ℝ×(ℝ×Ω)=>j z.1 (z.2.1,e.symm z.2.2)
   obtain ⟨O,oo,bO,ot,δ,dp,field,all,_⟩:=model.1 i
   obtain ⟨A,al,ah₂,ah₃,ap,aq,ac,el,mag,w,wp,d,dd,bd,wd,em,jet⟩:=
     the_original_normalized_zero_gravity_material_end_owns_its_actual_Einstein_Maxwell_near_horizon_limit_and_all_of_its_true_metric_Hessians_and_electromagnetic_gradients H X T (orientedStationaryTime up T) δ tp dp O oo (e i) bO field all
   refine ⟨⟨O,oo,ot,δ,w,d,⟨wp,dd⟩,wd,bd,A,?_,?_,jet⟩,?_,?_⟩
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
   · refine ⟨ap,aq,ac,el,mag,?_⟩
     intro z hz
     let L:=actualNHReferenceRadialScaleCL 0
     let K:=actualSingleNullCollarRead
     have coords : K (L z)=(0,0,(K z).2.2):=by
       ext <;> simp [K,L,actualSingleNullCollarRead,actualNHReferenceRadialScaleCL,axisRead,eAxis]
     have hz' : L z∈originalChargedGaussianWrittenRoom δ O:=by
       change K (L z)∈Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO)
       rw [coords]
       exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,hz.2.2⟩
     have pp:=field.2.1.2.2.2.2.1 (L z) hz'
     change 0<A.a z ∧ 0<A.a z*A.c z-(A.b z)^2
     exact ⟨by rw [ap];exact pp.1,A.positive z hz⟩
   · intro z
     let L:=actualNHReferenceRadialScaleCL 0
     let U:=chargedGaussianAngleInjection (chargedGaussianAngleProjection z)
     change A.ellV z=A.ellV U ∧ A.h₁ z=A.h₁ U ∧ A.h₂ z=A.h₂ U ∧ A.a z=A.a U ∧ A.b z=A.b U ∧ A.c z=A.c U ∧ A.ψ z=A.ψ U ∧ A.ζ z=A.ζ U
     have same:L z=L U:=by
       ext t;fin_cases t <;> simp [L,U,actualNHReferenceRadialScaleCL,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
     rw [al,ah₂,ah₃,ap,aq,ac,el,mag]
     simp only [Function.comp_apply,Pi.neg_apply,show actualNHReferenceRadialScaleCL 0 z=actualNHReferenceRadialScaleCL 0 U from same,and_self]
 choose A read using room
 exact ⟨A,read⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_counted_degenerate_reference_supplies_one_angular_only_eight_field_atlas_with_its_same_positive_screen_and_both_original_maxwell_observables
