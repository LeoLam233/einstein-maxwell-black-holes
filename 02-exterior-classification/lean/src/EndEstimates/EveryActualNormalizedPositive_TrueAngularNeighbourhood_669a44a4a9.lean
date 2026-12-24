import C30RTod6TheOneChosenClosedPhysicalRimBookOfTheRecedingCompactSolutionsKeepsItsEntireSignedHalfBallInsideTheirGenuineHyperbolicInverseDomainBeforeAnyLimit
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)

/-- One actual material meridian chart fits wholly inside the positive
half of a single normalized compact cap.  Its positive domain contains
every sufficiently short positive radius simultaneously on an open
neighbourhood of the original angular foot. -/
theorem c30rTod6_a_true_positive_normalized_meridian_cap_touches_the_missing_face_in_one_joint_physical_angular_neighbourhood
 (ε:ℝ)(ep:0<ε)(y:Ω)(O:Opens Ω)(hy:y∈O):
 let C:P→V:=fun p=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let D:Set V:=ball (0:V) 1∩{x|0<x 0}
 IsOpen D ∧ D.Nonempty ∧ D⊆closedBall (0:V) 1 ∧ (∀x∈D,0<x 0) ∧
 ∃(O₁:Opens Ω)(r:ℝ),y∈O₁ ∧ (O₁:Set Ω)⊆O ∧ 0<r ∧ MapsTo C (Ioo 0 r×ˢ(O₁:Set Ω)) D:=by
 intro C D
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 have cc:Continuous C:=L.continuous.comp (continuous_id.sub continuous_const)
 have c0:C (0,y)=0:=by change L ((0,y)-(0,y))=0;rw [sub_self,map_zero]
 have cen:(0,y)∈C ⁻¹' ball (0:V) 1:=by change C (0,y)∈ball (0:V) 1;rw [c0];exact mem_ball_self zero_lt_one
 obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (((isOpen_ball.preimage cc).mem_nhds cen))
 let O₁:Opens Ω:=⟨(O:Set Ω)∩ball y r,O.isOpen.inter isOpen_ball⟩
 have oy:y∈O₁:=⟨hy,mem_ball_self rp⟩
 have maps:MapsTo C (Ioo 0 r×ˢ(O₁:Set Ω)) D:=by
   rintro ⟨x,z⟩ h
   have px:x∈Ioo (0:ℝ) r:=h.1
   have zb:z∈ball y r:=h.2.2
   have xr:dist x 0<r:=by simpa [Real.dist_eq,abs_of_pos px.1] using px.2
   have bb:(x,z)∈ball ((0,y):P) r:=by
     change max (dist x 0) (dist z y)<r
     exact max_lt xr zb
   have slot:C (x,z) 0=x/ε:=by
     simp [C,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,div_eq_mul_inv]
   exact ⟨sub bb,by change 0<C (x,z) 0;rw [slot];exact div_pos px.1 ep⟩
 have use:(r/2,y)∈Ioo (0:ℝ) r×ˢ(O₁:Set Ω):=⟨⟨half_pos rp,half_lt_self rp⟩,oy⟩
 exact ⟨isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous),
   ⟨_,maps use⟩,fun _ h=>ball_subset_closedBall h.1,fun _ h=>h.2,O₁,r,oy,inter_subset_left,rp,maps⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_true_positive_normalized_meridian_cap_touches_the_missing_face_in_one_joint_physical_angular_neighbourhood
