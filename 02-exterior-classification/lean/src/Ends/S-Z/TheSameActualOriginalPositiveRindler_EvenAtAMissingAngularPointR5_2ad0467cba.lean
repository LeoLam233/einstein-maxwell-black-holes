import C30RSeatEndsTheSamePositiveReturnOfEachActualRindlerRoomReflectsTheOriginalMetricThroughBothSignedNormalDirectionsWithoutAddingTheMissingCornerToSpacetimeR4
import C30RSeatEndsTheAngularlyBlendedAmbientMetricOfEachActualNondegenerateCornerHasASymmetricGenuineExtensionOnTheWholeSignedRoomAndKeepsEveryValueOnTheClosedPhysicalWedge
import C30RSeatEndsTheOneTimelikeDifferenceOfTrueNormalAxesAndTheEntirePositiveThreePlaneOfTheirSumPersistInsideOneSignedOriginalCornerRoomR9
import C30RSeatEndsTheTrueOrderedRindlerAxesAndStrictPhysicalScreenAtTheirPossiblyMissingCornerGiveTheExactPositiveThreePlaneOfEverySymmetricExtensionOfThisSameMetricR3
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
/-- The negative normal difference and the positive three-plane agree on an
actual reflection-invariant open set. On its positive wedge the reader is
the original spacetime metric and on its opposite wedge it is its exact
pullback, including the two normal column signs. -/
theorem the_actual_original_metric_on_every_positive_finite_material_wedge_has_its_own_smooth_lorentzian_extension_invariant_under_both_normal_reflections_on_one_open_room_containing_its_original_or_virtual_corner
 {C':Type*}[TopologicalSpace C'](H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×C'→M)
 (κ T a d:ℝ)(gt:1<a)(dp:0<d)(i:C')(A:OriginalCountedPhysicalRindlerPatch H G κ i)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)):
 let x:=c30rTod5LiftArmScreen (A.θ i)
 let Q:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A.g)
 ∃U:Opens E,x∈U ∧ (U:Set E)⊆A.O ∧ MapsTo actualFaceReflectLinear U U ∧
 (∀ k l,ContDiffOn ℝ ∞ (fun z=>Q z k l) U) ∧
 (∀z,(Q z).transpose=Q z) ∧ actualGraphFaceMetricPull Q=Q ∧
 (∀z∈U,(Q z).det<0 ∧ chartB Q z (eAxis 0-eAxis 1) (eAxis 0-eAxis 1)<0 ∧
          ∀v:E,v≠0→v 0=v 1→0<chartB Q z v v) ∧
 (∀z∈U,0≤z 0→0≤z 1→Q z=A.g z) ∧
 (∀z∈U,0<z 0→0<z 1→A.X z∈H.outside ∧ A.X z=G ((z 0,z 1),A.θ.symm (z 2,z 3)) ∧ Q z=restMassActualNativeSpacetimeTensorPull A.X H.g z) ∧
 (∀z∈U,z 0≤0→z 1≤0→∀k l,Q z k l=actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*A.g (actualFaceReflectLinear z) k l):=by
 classical
 intro x Q
 let B:=actualFaceNullBlendedMetric A.g
 obtain ⟨r,rp,inc,sm,inv,old,real,det⟩:=
   the_same_physical_finite_horizon_return_materializes_a_symmetric_normal_reflection_extending_its_literal_original_metric_in_every_real_or_missing_angular_corner H G κ T a d gt dp i A ret
 have sym(z:E)(hz:z∈Metric.ball x r)(ap:0<z 0)(bp:0<z 1):(A.g z).transpose=A.g z:=by
   obtain ⟨_,_,_,raw,_⟩:=A.positive_room z (inc (Metric.ball_subset_closedBall hz)) ap bp
   rw [raw];ext k l
   exact H.norm_original_g_is_symmetric_at_physical_tangents _ _ _
 obtain ⟨qs,smooth,ri,read⟩:=the_symmetric_part_of_any_smooth_reflected_ambient_tensor_is_still_reflected_and_remains_exact_at_every_closed_wedge_point_of_the_same_symmetric_physical_side B A.g x r rp sm inv old sym
 have zero:x 0=0 ∧ x 1=0:=by simp [x,c30rTod5LiftArmScreen,eAxis]
 have xb:x∈Metric.ball x r:=Metric.mem_ball_self rp
 have rx:Q x=A.g x:=read x xb zero.1.ge zero.2.ge
 obtain ⟨neg,tim,spatial⟩:=the_original_double_null_axis_block_and_its_strict_physical_screen_pay_one_negative_line_and_the_whole_positive_three_plane_in_the_same_extended_matrix H G κ i A Q rx
 have small:=the_difference_of_the_two_normal_axes_and_their_exact_three_dimensional_spatial_complement_keep_the_lorentz_signature_on_a_single_open_neighborhood Q x
    (fun k l=>(smooth k l).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds xb)) neg (tim.trans_lt (by norm_num)) spatial
 obtain ⟨V,Vsub,vo,vx⟩:=_root_.mem_nhds_iff.mp (small.and (Metric.isOpen_ball.mem_nhds xb))
 let V':Opens E:=⟨V,vo⟩
 let U:=V' ⊓ (⟨actualFaceReflectLinear ⁻¹' V,vo.preimage actualFaceReflectLinear.continuous⟩:Opens E)
 have fixed:actualFaceReflectLinear x=x:=actualFaceReflectLinear_fixes_axis x (by simp [actualGraphNormalRadius,zero.1,zero.2])
 have rev:MapsTo actualFaceReflectLinear U U:=by
   intro z hz;refine ⟨hz.2,?_⟩;change actualFaceReflectLinear (actualFaceReflectLinear z)∈V;rw [actualFaceReflectLinear_involutive];exact hz.1
 have inside:(U:Set E)⊆Metric.ball x r:=fun _ h=>(Vsub h.1).2
 refine ⟨U,⟨vx,?_⟩,fun z h=>inc (Metric.ball_subset_closedBall (inside h)),rev,fun k l=>(smooth k l).mono inside,qs,ri,fun z hz=>(Vsub hz.1).1,fun z h=>read z (inside h),?_,?_⟩
 · change actualFaceReflectLinear x∈V;rw [fixed];exact vx
 · intro z hz p₀ p₁
   obtain ⟨rr,ww,_⟩:=real z (inside hz) p₀ p₁
   exact ⟨rr,ww,(read z (inside hz) p₀.le p₁.le).trans (A.positive_room z (inc (Metric.ball_subset_closedBall (inside hz))) p₀ p₁).2.2.2.1⟩
 · intro z hz z0 z1 k l
   have j0:0≤actualFaceReflectLinear z 0:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 0;linarith
   have j1:0≤actualFaceReflectLinear z 1:=by rw [actualFaceReflectLinear_slot];change 0≤(-1:ℝ)*z 1;linarith
   have rj:=read _ (inside (rev hz)) j0 j1
   have jr:=congrArg (fun field:Cov2=>field z k l) ri
   change actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*Q (actualGraphSpacetimeFaceReflect z) k l=Q z k l at jr
   rw [←actualFaceReflectLinear_reads_same] at jr
   exact jr.symm.trans (congrArg (fun m:Matrix Ix4 Ix4 ℝ=>actualGraphFaceMetricSign k*actualGraphFaceMetricSign l*m k l) rj)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_original_metric_on_every_positive_finite_material_wedge_has_its_own_smooth_lorentzian_extension_invariant_under_both_normal_reflections_on_one_open_room_containing_its_original_or_virtual_corner
