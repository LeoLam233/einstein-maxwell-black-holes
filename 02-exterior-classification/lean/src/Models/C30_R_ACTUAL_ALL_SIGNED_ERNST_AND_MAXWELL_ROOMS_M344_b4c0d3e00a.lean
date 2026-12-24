import TOD2_C30R_ACTUAL_THE_WHOLE_INTRINSIC_DEVELOPED_SHELL_AND_ITS_ORIGINAL_STATIONARY_MIXED_METRIC_DETERMINE_ONE_GLOBAL_ROTATION_AND_THE_COMPLETE_NATIVE_POLAR_GRAM_AND_LOG_ELECTRIC_GERMS_M256
import TOD2_C30R_ACTUAL_THE_ENTIRE_ORIGINAL_ROTATION_AND_MAGNETIC_ERNST_CONSTANT_IN_EACH_POSITIVE_PHYSICAL_SECTION_ROOM_ARE_FORCED_BY_THE_UNFOLDED_MAXWELL_AND_KOMAR_ROWS_OF_ITS_ONE_DIRAC_MARK_M274
import TOD2_C30R_ACTUAL_THE_ORIGINAL_SIGNED_MAGNETIC_ERNST_HEIGHT_IS_READ_ON_THE_ENTIRE_DEVELOPED_EXTERIOR_IN_EITHER_HANDEDNESS_WITH_THE_PHYSICAL_DETERMINANT_AND_NO_POLAR_EXCEPTIONS_M275
import TOD2_C30R_ACTUAL_ON_THE_ENTIRE_CONNECTED_TRUE_ROUND_EXTERIOR_ONE_SIGN_OF_THE_MAGNETIC_HEIGHT_IS_FORCED_EVEN_ACROSS_THE_EQUATOR_BY_THE_SAME_SMOOTH_PHYSICAL_ERNST_SCALAR_M289
import TOD2_C30R_ACTUAL_ONE_GENUINE_CARTESIAN_SHELL_READING_OF_THE_ORIGINAL_SHIFT_AND_MAGNETIC_HEIGHT_FIXES_THE_WHOLE_MASS_SPIN_CHARGE_LAPSE_IDENTITY_WITHOUT_CHOOSING_A_POLE_OR_ANGULAR_SIGN_M290

/-! All magnetic heights from the same source are fixed by just one sign on the complete shell. The physical parameter balance is then read in any one genuine native room and does not depend on which hemisphere or Hodge chart is sampled. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 PairedGeometry SpinClifford SpinEnd SpatialChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

theorem kn_actual_one_global_true_stationary_rotation_and_its_actual_Maxwell_and_Komar_cells_determine_the_continuous_original_signed_magnetic_height_at_every_single_orbit_and_its_dimensional_Kerr_parameters
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    (C:ActualSpatialMetricAtlas B) (base:B) (e:OpenPartialHomeomorph B SpaceModel)
    (c:SpaceModel) (v:Tangent) (r₀ μ β d:ℝ) (r0:0≤r₀) (mp:0<μ)
    (full:e.source=univ) (scope:e.target=actualRecoveryRadialExterior c r₀)
    (ei:ContMDiffOn CutModel CutModel ∞ e.symm e.target)
    (ac:∀q,ContMDiffOn CutModel CutModel ∞ (C.chart q) (C.chart q).source)
    (b u:B→ℝ) (ξ:B→SpaceModel→Tangent)
    (positive:∀q,let p:=C.chart q q; (C.metric q p).transpose=C.metric q p ∧ ∀w:Tangent,w≠0→0<spinPhysicalQuadratic (C.metric q p) w)
    (smooth:∀q i,DifferentiableAt ℝ (fun y=>ξ q y i) (C.chart q q)):
    (∀q y,y∈e.target∩(e.symm ⁻¹' (C.chart q).source)→
      let f:=C.chart q∘e.symm
      let j:=actualChartJacobian f y
      j.transpose*C.metric q (f y)*j=(μ^2/dist y c^2) • (1:SpinRealMatrix) ∧
      j.transpose *ᵥ (actualRecoveryLogDifferentialAxis (u∘(C.chart q).symm) (f y))=(dist y c^2)⁻¹ • (y-c).ofLp ∧
      actualRecoveryCovectorPull f (ξ q)=ᶠ[𝓝 y]knActualOriginalCartesianRotationLowered μ c v) →
    (∀q,let a:=C.chart q
      ∃O:Set SpaceModel,IsOpen O ∧ a q∈O ∧ O⊆a.target ∧ ContDiffOn ℝ ∞ (b∘a.symm) O ∧ ∀z∈O,
        let A:=actualSpinFrame (C.metric q z)
        A.transpose*actualRecoveryRotationHalfExterior (ξ q) z*A=
          b (a.symm z) • knActualPhysicalSpinFluxMatrix (A.transpose *ᵥ actualRecoveryLogDifferentialAxis (u∘a.symm) z) ∧
        b (a.symm z)^2+sq3 (A.transpose *ᵥ ξ q z)=1-β^2-d^2) →
    ∃ε:ℝ,(ε=1 ∨ ε= -1) ∧
      (∀q,b q=ε*(μ*dot3 v ((dist (e q) c)⁻¹ • (e q-c).ofLp))) ∧
      μ^2*sq3 v=1-β^2-d^2 ∧ (μ*d)^2+(μ^2)^2*sq3 v+(μ*β)^2=μ^2:=by
  intro reads native
  let bb:=b∘e.symm
  have facts(y:SpaceModel)(hy:y∈e.target):
      ContDiffAt ℝ ∞ bb y ∧ bb y^2=(μ*dot3 v ((dist y c)⁻¹ • (y-c).ofLp))^2 ∧
      μ^2*sq3 v=1-β^2-d^2 ∧ (μ*d)^2+(μ^2)^2*sq3 v+(μ*β)^2=μ^2:=by
    let q:=e.symm y
    let a:=C.chart q
    let f:=a∘e.symm
    let z:=a q
    let j:=actualChartJacobian f y
    let h:=C.metric q z
    let ee:=actualRecoveryLogDifferentialAxis (u∘a.symm) z
    have qa:q∈a.source:=C.memSource q
    have ay:a.symm z=q:=a.left_inv qa
    have oy:y∈e.target∩(e.symm ⁻¹' a.source):=⟨hy,qa⟩
    have fs:ContDiffAt ℝ ∞ f y:=contMDiffAt_iff_contDiffAt.mp
      (((ac q).contMDiffAt (a.open_source.mem_nhds qa)).comp y (ei.contMDiffAt (e.open_target.mem_nhds hy)))
    have far:0<dist y c:=r0.trans_lt (show r₀<dist y c from (show y∈actualRecoveryRadialExterior c r₀ from scope ▸ hy))
    obtain ⟨O,op,om,_,bs,law⟩:=native q
    have near:(b∘e.symm)=ᶠ[𝓝 y]((b∘a.symm)∘f):=by
      apply ((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)).tendsto.eventually (a.open_source.mem_nhds qa)).mono
      intro t ht
      change b (e.symm t)=b (a.symm (a (e.symm t)))
      rw [a.left_inv ht]
    have cs:ContDiffAt ℝ ∞ bb y:=((bs.contDiffAt (op.mem_nhds om)).comp y fs).congr_of_eventuallyEq near
    obtain ⟨gram,du,mix⟩:=reads q y oy
    have ff:=law z om
    rw [ay] at ff
    have sym(i k:Ix3):h i k=h k i:=congrArg (fun m:SpinRealMatrix=>m k i) (positive q).1
    have pos:∀w:Tangent,w≠0→0<spinPhysicalQuadratic h w:=(positive q).2
    have hd:0<h.det:=C.metricPositive q z (a.map_source qa)
    have angle:=kn_actual_the_real_native_angular_Ernst_height_is_the_height_along_the_same_physical_rotation_with_its_actual_source_chart_handedness_on_the_entire_raw_shell
      f (ξ q) c y v ee h μ (b q) mp far (fs.of_le (by norm_num)) (smooth q) sym pos hd ff.1 gram du mix
    have raw:j.transpose *ᵥ ξ q z=(μ^2/dist y c^2) • cross3 v (y-c).ofLp:=by
      have val:=mix.self_of_nhds
      change j.transpose *ᵥ ξ q z=(μ^2/knActualOriginalUnscaledRadiusSquared c y) • cross3 v (y-c).ofLp at val
      rwa [kn_actual_the_original_cartesian_coordinate_radius_squared_is_exactly_the_square_of_distance_to_the_single_actual_center] at val
    have distread:sq3 (y-c).ofLp=dist y c^2:=by
      rw [dist_eq_norm,←real_inner_self_eq_norm_sq,kn_actual_euclidean_real_inner_reads_the_original_oriented_three_component_dot]
      rfl
    have total:=kn_actual_a_single_actual_Gauss_and_metric_read_on_the_intrinsic_round_exterior_pays_its_full_dimensional_Kerr_Newman_parameter_identity_before_choosing_any_hemisphere_or_end_chart_orientation j h (ξ q z) v (y-c).ofLp (dist y c) μ (b q) β d mp far distread sym pos gram raw angle.2 ff.2
    exact ⟨cs,angle.2,total.2⟩
  let Ω:=actualRecoveryRadialExterior c r₀
  have later {y:SpaceModel}(hy:y∈Ω):y∈e.target:=by rw [scope];exact hy
  obtain ⟨ε,sign,all⟩:=kn_actual_a_single_global_sign_relates_the_same_physical_rotational_Ernst_height_to_the_same_axis_of_the_complete_original_developed_shell_without_orienting_individual_hemispheres c r₀ μ r0 mp v bb
    (fun y hy=>((facts y (later hy)).1.of_le (by norm_num)).contDiffWithinAt) (fun y hy=>(facts y (later hy)).2.1)
  have mem(q:B):q∈e.source:=full.symm ▸ mem_univ q
  refine ⟨ε,sign,?_,(facts (e base) (e.map_source (mem base))).2.2⟩
  intro q
  have h:=all (e q) (by simpa only [scope] using e.map_source (mem q))
  simpa only [bb,Function.comp_apply,e.left_inv (mem q)] using h

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_global_true_stationary_rotation_and_its_actual_Maxwell_and_Komar_cells_determine_the_continuous_original_signed_magnetic_height_at_every_single_orbit_and_its_dimensional_Kerr_parameters
