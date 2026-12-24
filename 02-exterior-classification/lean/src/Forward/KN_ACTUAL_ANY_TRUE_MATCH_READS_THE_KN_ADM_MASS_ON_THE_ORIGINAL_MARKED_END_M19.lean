import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CARTESIAN_REST_CHART_READS_THE_GENERATOR_METRIC_AND_DYONIC_FIELD_M19

/-! The published rest-mass obligation for an arbitrary original KN
matching. The inverse chart is the same physical chart on all large
shifted Cartesian radii; it includes the original selected end by the
strict bounded-radius Killing gap. No rest-chart registration or
mass parameter is adjoined. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_any_genuine_Kerr_Newman_match_reads_its_mass_on_the_true_original_rest_end
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (m:MatchesElectricKNAt H p α θ) :
    ReadsRestMassAt H p.mass α := by
  let P:=p.toPhysicalConverse
  obtain ⟨C,escape⟩:=p.kn_actual_any_published_match_has_the_same_normalized_marked_pair_and_radial_escape H α θ m
  obtain ⟨F,rad,read⟩:=p.kn_actual_same_original_physical_Cartesian_match_reads_the_scaled_generator_and_both_signed_tensors H α θ C
  obtain ⟨r,r₁,_,Z⟩:=kn_actual_one_cofinal_rest_tail_stays_in_entire_native_regular_room P 0 0 0 le_rfl
  have rp:0<r:=zero_lt_one.trans_le ((le_max_left _ _).trans r₁)
  let U:=knActualShiftedFourCartesianOpen P
  have sub:restTail r⊆(U:Set E):=fun z hz=>(Z z hz).1
  have topo:Continuous spatialOf:=knActualCartesianSpatialCL.continuous.congr kn_actual_shifted_Cartesian_spatial_projection_is_published
  let O:=H.outside∩F.toFun ⁻¹' restTail r
  have op:IsOpen O:=F.smooth.continuousOn.isOpen_inter_preimage H.actualOutside_isOpen (isOpen_lt continuous_const topo.norm)
  let L:ChartDiffeo (restTail r) O:=
    { toFun:=F.invFun
      invFun:=F.toFun
      mapsTo:=fun z hz=>⟨F.mapsInv (sub hz),by change F.toFun (F.invFun z)∈restTail r;rw [F.right_inv (sub hz)];exact hz⟩
      mapsInv:=fun _ hx=>hx.2
      left_inv:=fun _ hz=>F.right_inv (sub hz)
      right_inv:=fun _ hx=>F.left_inv hx.1
      smooth:=F.inv_smooth.mono sub
      inv_smooth:=F.smooth.mono inter_subset_left }
  obtain ⟨R,q⟩:=escape (r+P.M)
  refine ⟨m.2.1,r,rp,O,op,inter_subset_left,max H.R R,le_max_left _ _,?_,L,?_,?_⟩
  · intro x X
    let z:H.FarLabel:=⟨x,(le_max_left H.R R).trans_lt X⟩
    have hx:H.selectedEnd.ι x∈H.outside:=by
      change H.selectedEnd.ι z.val∈H.outside
      rw [←H.actualTailCut_val z];exact (H.actualTailCut z).val.property
    refine ⟨hx,?_⟩
    have rad₀:=q x ((le_max_right H.R R).trans_lt X)
    rw [rad _ hx] at rad₀
    change r<‖spatialOf (F.toFun (H.selectedEnd.ι x))‖
    linarith only [rad₀]
  · intro z Z₀
    exact (read ⟨z,sub Z₀⟩).1
  · intro ε ε0
    obtain ⟨a,A,h⟩:=kn_actual_same_written_axes_have_source_epsilon_r_mass_and_time P r ε ε0
    refine ⟨a,A,?_⟩
    intro z Z₀ i j
    let w:U:=⟨z,sub (A.trans_lt Z₀)⟩
    have g':=((read w).2 (eAxis i) (eAxis j)).1.trans (chartB_axes _ _ _ _)
    change ‖spatialOf z‖*|H.g (F.invFun z) (mfderiv STModel STModel F.invFun z (eAxis i))
      (mfderiv STModel STModel F.invFun z (eAxis j))-decayMonopole P.M z i j|<ε
    exact (congrArg (fun t:ℝ=>‖spatialOf z‖*|t-decayMonopole P.M z i j|) g').le.trans_lt ((h z Z₀).1 i j)

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_any_genuine_Kerr_Newman_match_reads_its_mass_on_the_true_original_rest_end
