import C30RSeatEndsTheFourOriginalChartColumnsOfTheFinalMeasuredReciprocalGaugeKeepTheActualNullPairAndTheUnchangedPositiveScreenOfItsChosenMissingArmR2
import C30RSeatEndsTheFinalSameMeasuredReciprocalFermiCoordinateOfAMissingArmActsOnBothOriginalFieldsByItsActualFullJacobianAndHasOneSmoothSignedNonsingularExtensionR2
import C30RSeatEndsTheNamedFermiNormalExponentialAndItsFinalMeasuredReciprocalGaugeReadExactlyTheTwoPositiveNormalCoordinatesOfTheOriginalPartlyMissingCountedTube
import C30RSeatEndsTheChosenPositiveWedgeOfOneFinalCountedMixedMaterialChartPaysItsFullTwoFieldSharpRindlerPriceAndAllOriginalTimeLevelCurvaturesR2
import C30RSeatEndsTheSameTwoActualOrthogonalNullAxesAndTheirPositivePairingForceTheRealBalancedDiagonalConormalToBeStrictlyTimelikeAtTheActualOrVirtualAngularFootR5
open Set Filter Function Matrix TopologicalSpace Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]



theorem each_named_arm_of_the_same_partly_missing_counted_tube_has_its_true_all_order_rindler_pair_and_spacelike_time_levels_with_bounded_original_mean_curvature
 {B:Type*}[TopologicalSpace B][ChartedSpace Y B]
 (H:ClassificationInput (M:=M) (S:=S))(G:(ℝ×ℝ)×B→M)
 (J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i)(up:Bool)
 (ν:C→B)(emb:IsOpenEmbedding ν)(ns:ContMDiff 𝓘(ℝ,Y) 𝓘(ℝ,Y) ∞ ν)
 (v:C→ℝ)(vs:ContMDiff 𝓘(ℝ,Y) RModel ∞ v)(vp:∀y,0<v y)
 (w:B→ℝ)(ws:ContMDiff 𝓘(ℝ,Y) RModel ∞ w)(write:(ℝ×ℝ)×C→M)
 (exactWrite:∀z,write z=actualArmSpacetimeRead J κ i (D.e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z))))
 (same:∀ᶠ z:(ℝ×ℝ)×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→
   G (z.1,ν z.2)=write (trueNormalFibreMove (Real.exp (-w (ν z.2))) z.1,z.2))
 (a₀ d:ℝ)(ag:1<a₀)(dp:0<d)
 (ret:∀p∈truePositiveNormalSquare d,(a₀*p.1,p.2/a₀)∈truePositiveNormalSquare d→∀y,
   H.flow.eval T (G (p,y))=G ((a₀*p.1,p.2/a₀),y)):
 let e:=chartAt Y i;let L:Y→B:=fun y=>ν (e.symm y)
 let a:Y→ℝ:=fun y=>v (e.symm y)*Real.exp (-w (L y))
 let Z:=c30rTod5ReciprocalFermiCoordinate up a ∘ originalSeparatedFourRead
 let X:=actualArmSpacetimeRead J κ i ∘ D.e ∘ Z
 OriginalCountedRindlerRoom H G X L κ (nativeArmOriginalCenter i):=by
 classical
 intro e L a Z X
 let x:=nativeArmOriginalCenter i
 let U:Set E:=(fun z:E=>(z 2,z 3)) ⁻¹' e.target
 have y₀:e i∈e.target:=e.map_source (mem_chart_source _ i)
 have cx:x=c30rTod5LiftArmScreen (e i):=rfl
 have sep:originalSeparatedFourRead x=(0,(0,e i)):=by
  rw [cx];ext <;>simp [originalSeparatedFourRead,c30rTod5LiftArmScreen,axisRead,eAxis]
 obtain ⟨sc,ap,read⟩:=the_final_measured_reciprocal_gauge_of_this_actual_named_missing_arm_reads_its_chosen_physical_tube_on_the_whole_positive_germ_of_its_own_original_angle H G J κ T i D up ν emb ns v vs vp w ws write exactWrite same
 have tr:Tendsto originalSeparatedFourRead (𝓝 x) (𝓝 (0,(0,e i))):=by simpa only [sep] using (originalSeparatedFourRead.continuous.tendsto x)
 have germ:∀ᶠ z:E in 𝓝 x,0<z 0→0<z 1→X z=G ((z 0,z 1),L (z 2,z 3)):=tr.eventually read
 obtain ⟨uo,ux,zs,rank,center,pos,block⟩:=
   the_same_actual_reciprocal_fermi_change_has_full_rank_and_the_two_exact_signed_normal_rows_in_its_original_four_physical_components H J κ T i D up a e.target e.open_target sc ap (e i) y₀ cx
 obtain ⟨O,ox,sm,neg,price,physical⟩:=
   the_same_final_reciprocal_recut_of_a_registered_material_fermi_writer_has_two_smooth_signed_physical_tensor_coefficients_and_the_actual_positive_rank_and_full_field_reading H J κ T i D Z x U uo ux zs rank center pos
 let g:Cov2:=actualCoordinatePull (D.e∘Z) D.G
 let f:=actualCoordinatePull (D.e∘Z) D.F
 have mat(u v:E):chartB g x u v=chartB D.G x (fderiv ℝ Z x u) (fderiv ℝ Z x v):=by
  have p(j k:Ix4):g x j k=chartB D.G x (fderiv ℝ Z x (eAxis j)) (fderiv ℝ Z x (eAxis k)):=(price j k).1
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,chartB_axes,p]
 have eqv(u v:E):chartB g x u v=(u 0*v 1+u 1*v 0)/2+chartB D.G x (c30rTod5LiftArmScreen (u 2,u 3)) (c30rTod5LiftArmScreen (v 2,v 3)):=(mat u v).trans (block u v)
 have scr(u v:Y):chartB g x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen v)=chartB D.G x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen v):=by
  have r(y:Y):c30rTod5LiftArmScreen y 0=0 ∧ c30rTod5LiftArmScreen y 1=0 ∧ (c30rTod5LiftArmScreen y 2,c30rTod5LiftArmScreen y 3)=y:=by
   rcases y with ⟨y,z⟩;simp [c30rTod5LiftArmScreen,eAxis]
  simpa only [(r u).1,(r u).2.1,(r v).1,(r v).2.1,(r u).2.2,(r v).2.2,zero_mul,add_zero,zero_div,zero_add] using eqv (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen v)
 have one (k:Ix4):g x 0 k=if k=1 then (1:ℝ)/2 else 0:=by
  rw [←chartB_axes g x 0 k,eqv];fin_cases k <;>norm_num [c30rTod5LiftArmScreen,eAxis]
 have two (k:Ix4):g x 1 k=if k=0 then (1:ℝ)/2 else 0:=by
  rw [←chartB_axes g x 1 k,eqv];fin_cases k <;>norm_num [c30rTod5LiftArmScreen,eAxis]
 have z0:x 0=0:=by rw [cx];simp [c30rTod5LiftArmScreen,eAxis]
 have z1:x 1=0:=by rw [cx];simp [c30rTod5LiftArmScreen,eAxis]
 apply the_literal_one_sided_event_reading_and_true_return_of_the_original_counted_chart_give_its_two_field_rindler_model_and_all_time_level_curvatures H G X L T a₀ κ d ag dp x z0 z1 ret germ O ox g f sm neg physical
 · intro u v;rw [eqv,scr]
 · intro u hu;rw [scr];exact (c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i D).1 u hu
 · exact (the_same_actual_two_null_axis_rows_make_the_genuine_balanced_diagonal_covector_strictly_timelike g x (1/2) (by norm_num) (neg x ox).ne one two).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_named_arm_of_the_same_partly_missing_counted_tube_has_its_true_all_order_rindler_pair_and_spacelike_time_levels_with_bounded_original_mean_curvature
