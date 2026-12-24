import C30RSeatEndsTheOriginalContinuousStationaryMotionInEveryActuallyCountedRindlerPatchSuppliesItsWholeSignedSmoothKillingFieldInThatVeryPatchEvenWhenTheTwoNormalVertexIsMissingR3
import C30RSeatEndsAnyActualSignedTwoAxisMaterialReadingOfTheOriginalStationaryMetricFieldAndGeneratorExtendsAllThreeLiteralErnstPotentialsAcrossItsPossiblyMissingCornerWithoutBoundaryTracesR3
import C30RSeatEndsARealPositiveNormalPairOfTheActualTerminalClockPaysItsOwnPeriodBoostAndCarriesTheIntrinsicRindlerModelOfItsPhysicalClockZeroCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- Both kinds of counted mixed end have the actual electromagnetic and
twist potentials, with exactly the old ADM constants, across both signed
normal coordinate axes.  Smoothness of the true stationary vector in this
same patch is reconstructed on the real positive wedge, not assumed at an
absent corner. The old zero-time Y and angle map are kept pointwise. -/
theorem each_true_original_two_normal_end_room_extends_its_three_literal_ADM_potentials_in_its_actual_angle_and_across_both_axes_even_if_its_original_vertex_is_not_a_spacetime_event
 (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)(Y:Ω×C→M)(κ η:ℝ)(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):
 ∃(O:Set E)(a b ψ:E→ℝ),IsOpen O ∧ c30rTod5LiftArmScreen (A.θ i)∈O ∧ O⊆A.O ∧
   ContDiffOn ℝ ∞ a O ∧ ContDiffOn ℝ ∞ b O ∧ ContDiffOn ℝ ∞ ψ O ∧
   ∀z∈O,0<z 0→0<z 1→let p:=Y ((z 0,z 1),A.θ.symm (z 2,z 3)); A.X z=p ∧ a z=adm.electric p ∧ b z=adm.magnetic p ∧ ψ z=adm.twist p:=by
 obtain ⟨U,T,uo,up,us,ts,eqT⟩:=a_true_mixed_material_patch_itself_pays_its_full_smooth_signed_Killing_field_from_the_positive_time_law_and_no_prior_differentiability_of_its_angular_labels H Y κ η ep F fc id₀ act i A
 let p:=c30rTod5LiftArmScreen (A.θ i)
 have za:p 0=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 have zb:p 1=0:=by simp [p,c30rTod5LiftArmScreen,eAxis]
 obtain ⟨W,a,b,ψ,wo,wp,wu,sa,sb,sψ,read⟩:=the_original_ernst_potentials_on_the_whole_actual_positive_quadrant_extend_across_its_true_material_origin_even_if_that_origin_is_not_a_spacetime_event
    H adm A.X U uo p up za zb A.g A.f T
    (fun j k=>((A.smooth j k).1).mono us) (fun j k=>((A.smooth j k).2).mono us) ts
    (fun z hz=>A.det z (us hz)) (fun z hz ha hb=>by
      obtain ⟨reg,out,_,g,f⟩:=A.positive_room z (us hz) ha hb
      exact ⟨reg.1,out,g,f,eqT z hz ha hb⟩)
 refine ⟨W,a,b,ψ,wo,wp,wu.trans us,sa,sb,sψ,?_⟩
 intro z hz ha hb q
 have xq:A.X z=q:=(A.positive_room z (us (wu hz)) ha hb).2.2.1
 refine ⟨xq,?_⟩;rw [←xq];exact read z hz ha hb
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_true_original_two_normal_end_room_extends_its_three_literal_ADM_potentials_in_its_actual_angle_and_across_both_axes_even_if_its_original_vertex_is_not_a_spacetime_event
