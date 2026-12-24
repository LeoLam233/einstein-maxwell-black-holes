import C30RTod6TheActualStationaryGeneratorInTheRegularFiniteComparisonCoordinatesIsThePhysicalBoostAndItsOwnAngularAction
import C30RSeatEndsTheOneCountedOrdinaryPositiveGravityEndHasItsOwnTrueTwoAxisGaussianWriterWithTheActualPhysicalStationaryMotionAndOriginalAngularScreenBeforeItsErnstDeformationR3
import C30RSeatEndsTheVerySameTruePositiveOrdinaryGaussianKeepsItsThreeContinuousSignedPotentialTracesWithTheGenuineStationaryVectorAndTheUnchangedCanonicalTensor
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Matrix ClassificationInput Tod4 Tod3.ChartCovariance Tod3.RestHarmonic WedgeEdge
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ×ℝ
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

/-- This angular action is stationary physical time, not a rescaled period
or an arbitrarily continued rotation on the double. -/
def c30rTod6OrdinaryPhysicalAngularMotion (up:Bool)(P:ℝ×C→C)(i:C)(u:ℝ×Ω):Ω:=
 let e:=chartAt Ω i
 e (P (orientedStationaryTime up u.1,e.symm u.2))

private theorem tod6_angular_smooth_on_ordinary_target
 (up:Bool)(P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀q,P (0,q)=q)
 (i:C)(u:Ω)(hu:u∈(chartAt Ω i).target):
 ContDiffAt ℝ ∞ (c30rTod6OrdinaryPhysicalAngularMotion up P i) (0,u):=by
 let e:=chartAt Ω i
 let t:ℝ×Ω→ℝ:=fun x=>orientedStationaryTime up x.1
 have ts:ContDiff ℝ ∞ t:=by cases up <;> simp only [t,orientedStationaryTime,ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
 have zs:ContDiff ℝ ∞ (fun v:ℝ×Ω=>v.2):=contDiff_snd
 have ec:ContMDiffAt PC PC ∞ e.symm u:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds hu)
 have sr:ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun v=>P (t v,e.symm v.2)) (0,u):=
  ps.contMDiffAt.comp _ ((contMDiffAt_iff_contDiffAt.mpr ts.contDiffAt).prodMk (ec.comp _ (contMDiffAt_iff_contDiffAt.mpr zs.contDiffAt)))
 have t₀:t (0,u)=0:=by cases up <;> simp [t,orientedStationaryTime]
 have inc:P (t (0,u),e.symm u)∈e.source:=by rw [t₀,id₀];exact e.map_target hu
 have out:ContMDiffAt PC PC ∞ e (P (t (0,u),e.symm u)):=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds inc)
 have outPull:ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun b:ℝ×Ω=>e (P (t b,e.symm b.2))) ((0:ℝ),u):=out.comp ((0:ℝ),u) sr
 exact contMDiffAt_iff_contDiffAt.mp outPull

private theorem tod6_ordinary_action_is_unmodified_original_on_both_null_axes
 (up:Bool)(κ:ℝ)(P:ℝ×C→C)(i:C):
 originalSignedAngularBoostInTheTrueMaterialPlane up κ P i=
 originalErnstTwoNormalAction (if up then κ else -κ) (c30rTod6OrdinaryPhysicalAngularMotion up P i):=by
 funext w
 cases up <;> simp [originalSignedAngularBoostInTheTrueMaterialPlane,originalErnstTwoNormalAction,
  orientedStationaryTime,c30rTod6OrdinaryPhysicalAngularMotion,nativeArmNormalCoord,originalErnstAngularCoordinateLift,neg_mul,mul_neg]

theorem c30rTod6_the_true_ordinary_material_action_in_its_own_subextreme_Gaussian_and_either_time_orientation_drives_the_regular_two_normal_boost_and_its_original_angular_motion
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(up:Bool)(κ T:ℝ)(kp:κ≠0)
 (P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀q,P (0,q)=q)(i:C)
 (A:ActualNativeGaussianFermiWriter H J κ T i)(foot:∀x∈A.O,(x 2,x 3)∈(chartAt Ω i).target)
 (act:∀x∈A.O,0<x 0→0<x 1→∀s:ℝ,J (κ*x 0*x 1/2) (Real.log (x 0)/κ+s,P (s,(chartAt Ω i).symm (x 2,x 3)))=
 H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i x)):
 let X:=actualArmSpacetimeRead J κ i
 let Pθ:=c30rTod6OrdinaryPhysicalAngularMotion up P i
 let k:=if up then κ else -κ
 ∀(μ ν:ℝ)(z:E),let F:=c30rTod6PhysicalNullRelabel μ ν;let v:=fderiv ℝ Pθ (0,(z 2,z 3)) (1,0)
 F z∈A.O→0<F z 0→0<F z 1→
 mfderiv STModel STModel X (F z) (F (c30rTod6TrueRegularBoostField k v z))=H.T (X (F z)):=by
 intro X Pθ k
 let B:=originalSignedAngularBoostInTheTrueMaterialPlane up κ P i
 have boost(x:E)(hx:x∈A.O):=the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part H J up κ kp P ps id₀ i x (foot x hx)
 let Pos:Set E:=(A.O:Set E)∩{z:E|0<z 0∧0<z 1}
 obtain ⟨_,motion⟩:=the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector H X B A.O Pos (fun z hz=>(boost z hz).1)
  inter_subset_left (fun z hz=>(A.raw z hz.1 hz.2.1 hz.2.2).1.1) (fun z hz=>(boost z hz.1).2.1)
  (fun z hz=>(boost z hz.1).2.2 hz.2.1 hz.2.2 (act z hz.1 hz.2.1 hz.2.2))
 intro μ ν z F v zin za zb
 have ang:((F z 2,F z 3):Ω)=(z 2,z 3):=by
  ext <;> simp [F,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead]
 have pTarget:(z 2,z 3)∈(chartAt Ω i).target:=ang ▸ foot (F z) zin
 have ok:=tod6_angular_smooth_on_ordinary_target up P ps id₀ i (z 2,z 3) pTarget
 have eq0:B=originalErnstTwoNormalAction k Pθ:=tod6_ordinary_action_is_unmodified_original_on_both_null_axes up κ P i
 have h:mfderiv STModel STModel X (F z) (genuineMaterialActionGenerator B (F z))=H.T (X (F z)):=motion (F z) ⟨zin,za,zb⟩
 rw [eq0,c30rTod6_the_real_positive_wedge_original_stationary_field_is_exactly_the_regular_boost_and_the_same_angular_velocity_under_its_true_unequal_null_unit_change k μ ν Pθ z ok] at h
 exact h

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_ordinary_material_action_in_its_own_subextreme_Gaussian_and_either_time_orientation_drives_the_regular_two_normal_boost_and_its_original_angular_motion
