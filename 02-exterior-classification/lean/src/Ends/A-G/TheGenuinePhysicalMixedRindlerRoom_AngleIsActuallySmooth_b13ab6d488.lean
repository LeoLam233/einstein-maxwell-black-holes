import C30RTod5EveryRindlerReceivingAngleIsActuallySmoothInTheExactRegisteredClockZeroSectionOfItsOwnCountedEnd
import C30RSeatEndsTheTrueCompleteAngularBodyMakesOneFiniteRindlerCoverWithOneActualWidthAndUniformCurvatureAndSharpTwoFieldOrdersForAllOfItsPresentAndOmittedCorners
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S C K:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][TopologicalSpace K]
variable {H:ClassificationInput (M:=M) (S:=S)}{G:Ω×K→M}{κ:ℝ}{k:K}
/-- This changes only the declared domain of the angular chart, not either underlying
function, the four-dimensional writer, or either of its physical tensors. -/
def originalRindlerRoomOnItsVerySameMeasuredOpenFoot (A:OriginalCountedPhysicalRindlerPatch H G κ k):
    OriginalCountedPhysicalRindlerPatch H G κ k:=
 { A with
   θ:=A.θ.restr A.near
   use:=by
     rw [A.θ.restr_source' A.near A.open_near]
     exact fun y hy=>⟨A.use hy,hy⟩ }

theorem the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen
 [ChartedSpace Ω C]{t:ℝ}(N:RestActualOriginalPhysicalEndReceipt H t)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))(low l:ℝ)(late:low≤l)
 (target:e.target=Ioi low×ˢ(univ:Set C))
 (smooth:letI:=H.actualOrbitChartedSpace
     ContMDiffOn CutModel (RModel.prod PC) ∞ e e.source ∧ ContMDiffOn (RModel.prod PC) CutModel ∞ e.symm e.target)
 (mark:C≃ₜK)(A:OriginalCountedPhysicalRindlerPatch H G κ k)
 (event:∀s>l,∀y:C,(N.product (0,e.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y)):
 let B:=originalRindlerRoomOnItsVerySameMeasuredOpenFoot A
 let a:=mark.toOpenPartialHomeomorph.trans B.θ
 a.source=mark ⁻¹' A.near ∧ ContMDiffOn PC PC ∞ a a.source ∧ ContMDiffOn PC PC ∞ a.symm a.target ∧
 B.X=A.X ∧ B.g=A.g ∧ B.f=A.f ∧ B.O=A.O ∧ B.near=A.near ∧
 (∀y,B.θ y=A.θ y) ∧ (∀z,B.θ.symm z=A.θ.symm z):=by
 intro B a
 let q:=c30rTod5RindlerOnTheSameOriginalAngle mark A.θ
 let U:=mark ⁻¹' A.near
 obtain ⟨_,fw,bw⟩:=c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads N e low l late target smooth mark G κ A event
 have exactSrc:B.θ.source=A.near:=(A.θ.restr_source' A.near A.open_near).trans (inter_eq_right.mpr A.use)
 have source:a.source=U:=by
   ext y
   change (y∈(univ:Set C) ∧ mark y∈B.θ.source) ↔ mark y∈A.near
   rw [exactSrc];simp
 have subset:a.target⊆q.symm ⁻¹' U∩q.target:=by
   intro z hz
   have atSrc:=a.map_target hz
   rw [source] at atSrc
   refine ⟨atSrc,?_⟩
   have aq:(a.symm z)∈q.source:=by
     change a.symm z∈(univ:Set C) ∧ mark (a.symm z)∈A.θ.source
     exact ⟨mem_univ _,A.use atSrc⟩
   have got:=q.map_source aq
   change a (a.symm z)∈q.target at got
   simpa only [a.right_inv hz] using got
 refine ⟨source,?_,bw.mono subset,rfl,rfl,rfl,rfl,rfl,(fun _=>rfl),(fun _=>rfl)⟩
 rw [source];exact fw
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_mixed_clock_makes_both_directions_of_its_true_receiving_angle_smooth_on_the_whole_physical_foot_without_changing_the_normal_writer_or_screen
