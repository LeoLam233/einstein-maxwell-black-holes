import C30RSeatEndsTheActualWhollyAttainedMixedEndKeepsItsOnePhysicalSignedExponentialItsTrueUniformRindlerTwoFieldAtlasAndBoundedMeanCurvatureOnEveryTranslateOfItsExactBalancedTimeR2
open Set Filter Function Topology MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

local notation "E" => SpaceTimeModel
theorem a_fixed_genuine_normal_writer_with_its_own_two_null_legs_and_periodic_boost_pays_the_whole_actual_rindler_atlas_on_its_unchanged_compact_angle
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C][CompactSpace C]
 (H:ClassificationInput (M:=M) (S:=S))(Y:(ℝ×ℝ)×C→M)(κ T a d:ℝ)(ag:1<a)(dp:0<d)
 (q:C→M)(k n:C→SpaceTimeModel)
 (full:∀y:C,let I:=𝓘(ℝ,ℝ×ℝ)
   (∀ᶠ z:(ℝ×ℝ)×C in 𝓝 (0,y),∃W:OpenPartialHomeomorph ((ℝ×ℝ)×C) M,
     z∈W.source ∧ Y=ᶠ[𝓝 z]W ∧ ContMDiffAt (I.prod I) STModel ∞ Y z ∧ ContMDiffAt STModel (I.prod I) ∞ W.symm (Y z)) ∧
   Y (0,y)=q y ∧
   (∀u v:ℝ×ℝ,(show SpaceTimeModel from mfderiv (I.prod I) STModel Y (0,y) (u,v))=
     u.1 • k y+u.2 • n y+(show SpaceTimeModel from mfderiv I STModel q y v)) ∧
   H.g (q y) (k y) (k y)=0 ∧ H.g (q y) (n y) (n y)=0 ∧ H.g (q y) (k y) (n y)=1/2 ∧
   ∀v:ℝ×ℝ,let u:SpaceTimeModel:=mfderiv I STModel q y v
     H.g (q y) (k y) u=0 ∧ H.g (q y) (n y) u=0)
 (inside:∀p∈truePositiveNormalSquare d,∀y,Y (p,y)∈H.outside)
 (ret:∀p∈truePositiveNormalSquare d,(a*p.1,p.2/a)∈truePositiveNormalSquare d→∀y,H.flow.eval T (Y (p,y))=Y ((a*p.1,p.2/a),y)):
 OriginalFiniteTrueAllTimeRindlerAtlas H Y κ:=by
 classical
 let I:=𝓘(ℝ,ℝ×ℝ)
 apply one_original_compact_angle_with_these_actual_material_room_writers_has_a_finite_unified_width_both_fields_at_all_orders_and_uniform_all_time_mean_curvatures
 intro y
 obtain ⟨room,zero,jet,kk,nn,kn,ort⟩:=full y
 let A:=mfderiv I STModel q y
 have origin:Y (0,y)=q y:=zero
 have gkk:H.g (Y (0,y)) (k y) (k y)=0:=origin.symm ▸ kk
 have gnn:H.g (Y (0,y)) (n y) (n y)=0:=origin.symm ▸ nn
 have gkn:H.g (Y (0,y)) (k y) (n y)=1/2:=origin.symm ▸ kn
 have gorth(v:ℝ×ℝ):H.g (Y (0,y)) (A v) (k y)=0 ∧ H.g (Y (0,y)) (A v) (n y)=0:=by
   rw [origin,H.norm_original_g_is_symmetric_at_physical_tangents (q y) (A v) (k y),H.norm_original_g_is_symmetric_at_physical_tangents (q y) (A v) (n y)]
   exact ⟨(ort v).1,(ort v).2⟩
 obtain ⟨O,op,regY,sm,neg,block,screen,tim⟩:=
   a_genuine_smooth_signed_physical_material_normal_room_reads_the_same_actual_two_fields_with_an_exact_half_null_pair_and_positive_screen_in_its_own_written_angle H Y y room (k y) (n y) A jet gkk gnn gkn gorth
 let θ:=chartAt (ℝ×ℝ) y
 let p:=nativeArmOriginalCenter y
 let χ:=fun z:E=>((z 0,z 1),θ.symm (z 2,z 3))
 let Z:=Y∘χ
 let g:Cov2:=restMassActualNativeSpacetimeTensorPull Z H.g
 let f:Cov2:=restMassActualNativeSpacetimeTensorPull Z H.F
 have p0:p 0=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 have p1:p 1=0:=by simp [p,nativeArmOriginalCenter,eAxis]
 let V:Opens E:=⟨(O:Set E)∩{z:E|z 0<d ∧ z 1<d},O.isOpen.inter ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))⟩
 have vp:p∈V:=⟨op,p0.symm ▸ dp,p1.symm ▸ dp⟩
 have incl:(V:Set E)⊆O:=inter_subset_left
 refine ⟨θ,mem_chart_source _ y,Z,?_⟩
 change OriginalCountedRindlerRoom H Y Z θ.symm κ p
 apply the_literal_one_sided_event_reading_and_true_return_of_the_original_counted_chart_give_its_two_field_rindler_model_and_all_time_level_curvatures H Y Z θ.symm T a κ d ag dp p p0 p1 ret (Eventually.of_forall (fun _ _ _=>rfl)) V vp g f
 · exact fun j l=>⟨((sm j l).1).mono incl,((sm j l).2).mono incl⟩
 · exact fun z hz=>neg z hz.1
 · intro z hz az bz;exact ⟨regY z hz.1,inside _ ⟨⟨az,hz.2.1⟩,bz,hz.2.2⟩ _,rfl,rfl⟩
 · exact block
 · exact screen
 · exact tim
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_fixed_genuine_normal_writer_with_its_own_two_null_legs_and_periodic_boost_pays_the_whole_actual_rindler_atlas_on_its_unchanged_compact_angle
