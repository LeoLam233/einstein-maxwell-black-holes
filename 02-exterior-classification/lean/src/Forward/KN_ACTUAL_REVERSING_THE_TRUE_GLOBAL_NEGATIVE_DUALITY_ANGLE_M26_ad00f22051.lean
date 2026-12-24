import TOD2_FORWARD_KN_ACTUAL_ANTIPODAL_SPATIAL_FRAME_PRESERVES_THE_TRUE_NATIVE_METRIC_AND_NEGATES_ONLY_THE_MAGNETIC_CHARGE_M25
import TOD2_FORWARD_KN_ACTUAL_NATIVE_INVERSE_METRIC_GENERATOR_AND_FARADAY_ARE_SUFFICIENT_FOR_PUBLIC_MATCH_M19
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CARTESIAN_REST_CHART_READS_THE_GENERATOR_METRIC_AND_DYONIC_FIELD_M19

/-! Re-identify a space-reversed original KN exterior, including both
axes, with the same mass and spin and opposite duality angle. This
allows the selected original end to choose its magnetic orientation. -/
namespace EMClassification.KNParameters
open Set Filter Function Metric KNConverse ConverseGlue MPCenters
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_the_very_same_original_exterior_matches_the_opposite_duality_angle_in_its_spatial_parity_chart
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (m:MatchesElectricKNAt H p α θ) :
    MatchesElectricKNAt H p α (-θ) := by
  let P:=p.toPhysicalConverse
  let U:=knActualShiftedFourCartesianOpen P
  let I:=knActualNativeFullSpatialParity
  obtain ⟨C,_⟩:=p.kn_actual_any_published_match_has_the_same_normalized_marked_pair_and_radial_escape H α θ m
  obtain ⟨F,_,pair⟩:=p.kn_actual_same_original_physical_Cartesian_match_reads_the_scaled_generator_and_both_signed_tensors H α θ C
  have iv (z:E):I (I z)=z:=(kn_actual_full_native_spatial_parity_preserves_time_and_negates_all_three_actual_components z).2.2
  have dom (z:E):I z∈U ↔ z∈U:=kn_actual_true_spatial_parity_maps_its_whole_original_radial_exterior_to_itself P z
  have sm:ContMDiff STModel STModel ∞ I:=contMDiff_iff_contDiff.mpr I.contDiff
  let G:ChartDiffeo H.outside (U:Set E):=
    { toFun:=I∘F.toFun
      invFun:=F.invFun∘I
      mapsTo:=fun x X=>(dom _).2 (F.mapsTo X)
      mapsInv:=fun z Z=>F.mapsInv ((dom _).2 Z)
      smooth:=sm.comp_contMDiffOn F.smooth
      inv_smooth:=F.inv_smooth.comp sm.contMDiffOn (fun z Z=>(dom z).2 Z)
      left_inv:=by
        intro x X
        change F.invFun (I (I (F.toFun x)))=x
        rw [iv,F.left_inv X]
      right_inv:=by
        intro z Z
        change I (F.toFun (F.invFun (I z)))=z
        rw [F.right_inv ((dom _).2 Z),iv] }
  apply p.kn_actual_a_true_inverse_rest_chart_and_the_tensors_are_sufficient_for_the_public_KN_match H α (-θ) m.1 m.2.1 G
  intro z x J
  let w:U:=⟨I z.val,(dom _).2 z.property⟩
  have hd:MDifferentiableAt STModel STModel F.invFun (I z.val):=(F.inv_smooth.contMDiffAt (U.isOpen.mem_nhds w.property)).mdifferentiableAt (by simp)
  have di:mfderiv STModel STModel I z.val=I:=mfderiv_eq_fderiv.trans I.fderiv
  have derivative (u:E):(J u:E)=mfderiv STModel STModel F.invFun w.val (I u):=by
    change (mfderiv STModel STModel (F.invFun∘I) z.val u:E)=_
    rw [mfderiv_comp_apply z.val hd (sm.contMDiffAt.mdifferentiableAt (by simp)) u,di]
    rfl
  have time:I (eAxis 0)=eAxis 0:=by
    change (axisRead 0 (eAxis 0)) • eAxis 0-actualSphereHomotopySpatialInclusion (actualSingleCoulombSpatialProjection (eAxis 0))=_
    rw [(mp_actual_one_pole_spatial_projection_slots 0).1,map_zero,sub_zero]
    change (1:ℝ) • eAxis 0=eAxis 0
    rw [one_smul]
  refine ⟨(derivative _).trans ((congrArg (fun v:E=>(mfderiv STModel STModel F.invFun w.val v:E)) time).trans (pair w).1),?_⟩
  intro u v
  obtain ⟨kg,kf⟩:=(pair w).2 (I u) (I v)
  obtain ⟨g₀,f₀⟩:=kn_actual_reflecting_all_spatial_rows_preserves_the_exterior_metric_and_flips_exactly_its_magnetic_coefficient P
    (p.electric*Real.cos θ) (p.electric*Real.sin θ) z u v
  rw [derivative,derivative]
  refine ⟨kg.trans g₀,?_⟩
  simp only [Real.cos_neg,Real.sin_neg,mul_neg]
  exact kf.trans f₀

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_the_very_same_original_exterior_matches_the_opposite_duality_angle_in_its_spatial_parity_chart
