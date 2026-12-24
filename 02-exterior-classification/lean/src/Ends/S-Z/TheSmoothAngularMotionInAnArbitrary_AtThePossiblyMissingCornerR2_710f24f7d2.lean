import C30RSeatEndsThePhysicalWriterOfThePositiveQuadrantOfEveryOriginalRegisteredGaussianArmHasASmoothFourDimensionalInverseInItsOwnFermiRoomWithoutAdjoiningAMissingVertexR3
import C30RSeatEndsTheWholeSignedOrdinaryGaussianEndHasThePhysicalStationaryVectorOfItsOwnTrueTimeAndAngularActionWithAllGaussianTimeDerivativesIdenticallyZeroR3
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ClassificationInput Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×Ω)
local notation "I₃" => 𝓘(ℝ,V₃)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

def originalErnstAngularCoordinateLift (a b:ℝ)(y:Ω):E:=
 a • eAxis 0+b • eAxis 1+y.1 • eAxis 2+y.2 • eAxis 3

def originalErnstTwoNormalAction (κ:ℝ)(P:V₃→Ω)(w:ℝ×E):E:=
 originalErnstAngularCoordinateLift (Real.exp (κ*w.1)*(w.2 0)) (Real.exp (-(κ*w.1))*(w.2 1)) (P (w.1,(w.2 2,w.2 3)))

/-- The angular chart in the finite Rindler book need only be a topological
chart.  A local inverse at one actual strictly positive point recovers the
jointly smooth angular germ. Neither the true nor a fictive endpoint is used. -/
theorem the_two_normal_stationary_motion_in_this_same_angular_room_is_jointly_smooth_because_one_real_positive_transverse_sheet_reads_it_through_the_original_isometry
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(κ a b:ℝ)(y:Ω)(P:V₃→Ω)
 (id₀:P (0,y)=y)(ct:ContinuousAt P (0,y))(reg:PhysicalRegularAt X (originalErnstAngularCoordinateLift a b y))
 (act:∀ᶠ w:V₃ in 𝓝 (0,y),
   X (originalErnstAngularCoordinateLift (Real.exp (κ*w.1)*a) (Real.exp (-(κ*w.1))*b) (P w))=
     H.flow.eval w.1 (X (originalErnstAngularCoordinateLift a b w.2))):
 ContDiffAt ℝ ∞ P (0,y):=by
 let z:=originalErnstAngularCoordinateLift a b y
 let j:V₃→E:=fun w=>originalErnstAngularCoordinateLift a b w.2
 let A:V₃→E:=fun w=>originalErnstAngularCoordinateLift (Real.exp (κ*w.1)*a) (Real.exp (-(κ*w.1))*b) (P w)
 let h:V₃→M:=fun w=>H.flow.eval w.1 (X (j w))
 let β:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 have ca:ContinuousAt A (0,y):=by
   dsimp only [A,originalErnstAngularCoordinateLift]
   have k:ContinuousAt (fun w:V₃=>κ*w.1) (0,y):=continuousAt_const.mul continuousAt_fst
   exact (((((Real.continuous_exp.continuousAt.comp k).mul continuousAt_const).smul continuousAt_const).add
    (((Real.continuous_exp.continuousAt.comp k.neg).mul continuousAt_const).smul continuousAt_const)).add
    (ct.fst.smul continuousAt_const)).add (ct.snd.smul continuousAt_const)
 have az:A (0,y)=z:=by simp [A,z,originalErnstAngularCoordinateLift,id₀]
 have js:ContDiff ℝ ∞ j:=by dsimp only [j,originalErnstAngularCoordinateLift];fun_prop
 obtain ⟨e,ze,own,xs,inv⟩:=a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source X z reg
 have h0:h (0,y)=X z:=H.flow.zero _
 have jm:ContMDiffAt I₃ STModel ∞ j (0,y):=contMDiffAt_iff_contDiffAt.mpr js.contDiffAt
 have xjm:ContMDiffAt I₃ STModel ∞ (X∘j) (0,y):=xs.comp (0,y) jm
 have one:ContMDiffAt I₃ RModel ∞ (Prod.fst:V₃→ℝ) (0,y):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
 have hs:ContMDiffAt I₃ STModel ∞ h (0,y):=H.flow_smooth.contMDiffAt.comp _ (one.prodMk xjm)
 have hi:ContMDiffAt STModel STModel ∞ e.symm (h (0,y)):=by rw [h0];exact inv
 have rr:ContDiffAt ℝ ∞ (fun w:V₃=>β (e.symm (h w))) (0,y):=contMDiffAt_iff_contDiffAt.mp
   ((contMDiffAt_iff_contDiffAt.mpr β.contDiff.contDiffAt).comp _ (hi.comp _ hs))
 have ta:Tendsto A (𝓝 (0,y)) (𝓝 z):=by simpa only [az] using ca.tendsto
 apply rr.congr_of_eventuallyEq
 filter_upwards [act,ta.eventually own,ta.eventually (e.open_source.mem_nhds ze)] with w move same live
 change P w=β (e.symm (h w))
 have key:e.symm (h w)=A w:=by
   rw [show h w=X (A w) from move.symm,same,e.left_inv live]
 rw [key]
 simp [β,A,originalErnstAngularCoordinateLift,axisRead,eAxis]

theorem the_same_actual_two_normal_angular_motion_has_one_smooth_signed_material_generator_and_the_true_spacetime_generator_on_every_live_ordinary_point
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(κ:ℝ)(P:V₃→Ω)(O U:Set E)(inc:U⊆O)
 (angle:∀x∈O,ContDiffAt ℝ ∞ P (0,(x 2,x 3)))(p₀:∀x∈U,P (0,(x 2,x 3))=(x 2,x 3))
 (xs:∀x∈U,ContMDiffAt STModel STModel ∞ X x)
 (motion:∀x∈U,∀ᶠ t:ℝ in 𝓝 0,X (originalErnstTwoNormalAction κ P (t,x))=H.flow.eval t (X x)):
 let T:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 ContDiffOn ℝ ∞ T O ∧ ∀x∈U,mfderiv STModel STModel X x (T x)=H.T (X x):=by
 intro T
 apply the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector H X (originalErnstTwoNormalAction κ P) O U _ inc xs _ motion
 · intro x hx
   have k:ContDiff ℝ ∞ (fun w:ℝ×E=>κ*w.1):=contDiff_const.mul contDiff_fst
   have e(j:Ix4):ContDiff ℝ ∞ (fun w:ℝ×E=>w.2 j):=(axisRead j).contDiff.comp contDiff_snd
   have ang:= (angle x hx).comp (0,x) (contDiff_fst.prodMk ((e 2).prodMk (e 3))).contDiffAt
   exact ((((((Real.contDiff_exp.comp k).mul (e 0)).contDiffAt.smul contDiffAt_const).add
    (((Real.contDiff_exp.comp k.neg).mul (e 1)).contDiffAt.smul contDiffAt_const)).add
    ((contDiffAt_fst.comp _ ang).smul contDiffAt_const)).add ((contDiffAt_snd.comp _ ang).smul contDiffAt_const))
 · intro x hx
   dsimp only [originalErnstTwoNormalAction,originalErnstAngularCoordinateLift]
   rw [p₀ x hx]
   ext i;fin_cases i <;> simp [eAxis]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_normal_stationary_motion_in_this_same_angular_room_is_jointly_smooth_because_one_real_positive_transverse_sheet_reads_it_through_the_original_isometry
#print axioms EMClassification.C30RSeatEnds.the_same_actual_two_normal_angular_motion_has_one_smooth_signed_material_generator_and_the_true_spacetime_generator_on_every_live_ordinary_point
