import TOD4_GRAPH_FACE_ACTUAL_SMOOTH_SYMMETRIC_SHRINK_R2
import C30RSeatEndsTheActualOrVirtualAngularZeroSectionOfEveryPositiveReturnRindlerPatchIsTotallyGeodesicForItsOwnSignedMetricAndItsTrueExteriorTimeDirectionIsStrictlyTimelikeR3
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
theorem the_original_double_null_axis_block_and_its_strict_physical_screen_pay_one_negative_line_and_the_whole_positive_three_plane_in_the_same_extended_matrix
 {C:Type*}[TopologicalSpace C](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C→M)(κ:ℝ)(i:C)
 (A:OriginalCountedPhysicalRindlerPatch H G κ i)(Q:Cov2)
 (read:Q (c30rTod5LiftArmScreen (A.θ i))=A.g (c30rTod5LiftArmScreen (A.θ i))):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 (Q x).det<0 ∧ chartB Q x (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)= -1 ∧
 ∀v:E,v≠0→v 0=v 1→0<chartB Q x v v:=by
 classical
 intro x
 have r:Q x=A.g x:=read
 have same(u v:E):chartB Q x u v=chartB A.g x u v:=by simp only [chartB_eval,r]
 have xo:x∈A.O:=A.in_chart (A.foot i A.center)
 refine ⟨r.symm ▸ A.det x xo,?_,?_⟩
 · rw [same,A.true_block.1];norm_num [eAxis,c30rTod5LiftArmScreen]
 · intro v vn eq
   rw [same,A.true_block.1]
   change 0<(v 0*v 1+v 1*v 0)/2+chartB A.g x (c30rTod5LiftArmScreen (v 2,v 3)) (c30rTod5LiftArmScreen (v 2,v 3))
   by_cases h:(v 2,v 3)=(0:ℝ×ℝ)
   · have s2:v 2=0:=congrArg Prod.fst h
     have s3:v 3=0:=congrArg Prod.snd h
     have t:v 0≠0:=by
       intro vm;apply vn
       apply PiLp.ext;intro k;fin_cases k
       · exact vm
       · exact eq.symm.trans vm
       · exact s2
       · exact s3
     have zz:c30rTod5LiftArmScreen (0:ℝ×ℝ)=0:=by change c30rTod5LiftArmScreen (0,0)=0;simp [c30rTod5LiftArmScreen]
     simp only [h,zz,map_zero,_root_.zero_apply,add_zero,←eq]
     nlinarith only [sq_pos_of_ne_zero t]
   · have sp:=A.true_block.2 _ h
     rw [←eq];nlinarith only [sp,sq_nonneg (v 0)]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_double_null_axis_block_and_its_strict_physical_screen_pay_one_negative_line_and_the_whole_positive_three_plane_in_the_same_extended_matrix
