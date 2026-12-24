import C30RSeatEndsTheSameActualOriginalPositiveRindlerWedgeOwnsASmoothSymmetricLorentzianAmbientExtensionInvariantUnderTheOppositeQuadrantReflectionEvenAtAMissingAngularPointR5
import C30RSeatEndsTheSameActualStationaryFaradayFieldHasAnAlternatingSignedTwoNormalExtensionEverywhereWithReversedNormalLegsAndUnchangedPhysicalValuesOnTheOriginalExterior
open Set Filter Function Metric TopologicalSpace Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
theorem the_original_physical_corner_admits_a_single_signed_lorentzian_electromagnetic_room_with_the_literal_metric_and_alternating_two_form_on_its_own_exterior_and_true_reflected_side
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 (κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')(A:OriginalCountedPhysicalRindlerPatch H G κ i)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let B:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A.g)
 let F:=originalFiniteFaceAlternatingRecord (actualFaceNullBlendedMetric A.f)
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆A.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀k l,ContDiffOn ℝ ∞ (fun z=>B z k l) U ∧ ContDiffOn ℝ ∞ (fun z=>F z k l) U) ∧
 (∀z,(B z).transpose=B z ∧ (F z).transpose= -F z) ∧
 (actualGraphFaceMetricPull B=B ∧ actualGraphFaceMetricPull F=F) ∧
 (∀z∈U,(B z).det<0 ∧ chartB B z (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0 ∧
      ∀v:E,v≠0→v 0=v 1→0<chartB B z v v) ∧
 (∀z∈U,0≤z 0→0≤z 1→B z=A.g z ∧ F z=A.f z) ∧
 (∀z∈U,0<z 0→0<z 1→A.X z∈H.outside ∧ A.X z=G ((z 0,z 1),A.θ.symm (z 2,z 3)) ∧
      B z=restMassActualNativeSpacetimeTensorPull A.X H.g z ∧
      F z=restMassActualNativeSpacetimeTensorPull A.X H.F z) ∧
 (∀z∈U,z 0≤0→z 1≤0→∀k l,
      B z k l=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*A.g (actualFaceReflectLinear z) k l ∧
      F z k l=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*A.f (actualFaceReflectLinear z) k l):=by
 classical
 intro x B F
 obtain ⟨L,xl,ls,li,lC,lS,lJ,lLor,lcl,lpos,lneg⟩:=the_actual_original_metric_on_every_positive_finite_material_wedge_has_its_own_smooth_lorentzian_extension_invariant_under_both_normal_reflections_on_one_open_room_containing_its_original_or_virtual_corner H G κ T a d gt dp i A ret
 obtain ⟨V,xv,_,vi,vA,vC,vJ,vcl,vpos,vneg⟩:=the_actual_original_Faraday_two_form_has_a_genuinely_alternating_smooth_invariant_signed_extension_with_all_its_own_physical_values_on_the_exterior_and_its_double_normal_image H G κ T a d gt dp i A ret
 let U:Opens E:=L⊓V
 have left:(U:Set E)⊆L:=fun _ hz=>hz.1
 have right:(U:Set E)⊆V:=fun _ hz=>hz.2
 refine ⟨U,⟨xl,xv⟩,left.trans ls,fun _ hz=>⟨li hz.1,vi hz.2⟩,
   fun k l=>⟨(lC k l).mono left,(vC k l).mono right⟩,
   fun z=>⟨lS z,vA z⟩,⟨lJ,vJ⟩,
   fun z hz=>lLor z (left hz),fun z hz za zb=>⟨lcl z (left hz) za zb,vcl z (right hz) za zb⟩,?_,?_⟩
 · intro z hz za zb
   obtain ⟨oz,rz,mz⟩:=lpos z (left hz) za zb
   exact ⟨oz,rz,mz,vpos z (right hz) za zb⟩
 · intro z hz za zb k l
   exact ⟨lneg z (left hz) za zb k l,vneg z (right hz) za zb k l⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_physical_corner_admits_a_single_signed_lorentzian_electromagnetic_room_with_the_literal_metric_and_alternating_two_form_on_its_own_exterior_and_true_reflected_side
