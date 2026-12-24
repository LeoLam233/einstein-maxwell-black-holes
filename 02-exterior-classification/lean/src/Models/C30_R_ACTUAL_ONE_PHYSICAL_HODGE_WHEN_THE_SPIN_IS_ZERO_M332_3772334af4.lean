import TOD2_C30R_ACTUAL_THE_TRUE_ORIGINAL_KILLING_COLUMN_AND_GENERATED_SHELL_CHART_FIX_ONE_GLOBAL_PHYSICAL_HODGE_HANDEDNESS_ON_ALL_ANGLES_BEFORE_USING_ANY_NONZERO_FIELD_OR_AXIAL_SAMPLE_M304
import TOD2_C30R_ACTUAL_ONE_GENUINE_CARTESIAN_SHELL_READING_OF_THE_ORIGINAL_SHIFT_AND_MAGNETIC_HEIGHT_FIXES_THE_WHOLE_MASS_SPIN_CHARGE_LAPSE_IDENTITY_WITHOUT_CHOOSING_A_POLE_OR_ANGULAR_SIGN_M290
import TOD2_C30R_ACTUAL_THE_WHOLE_INTRINSIC_DEVELOPED_SHELL_AND_ITS_ORIGINAL_STATIONARY_MIXED_METRIC_DETERMINE_ONE_GLOBAL_ROTATION_AND_THE_COMPLETE_NATIVE_POLAR_GRAM_AND_LOG_ELECTRIC_GERMS_M256

/-! The parity determining the signed genuine Ernst height is the original spacetime Hodge parity on the section, not a sign selected afterward by evaluating a nonvanishing axial component. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function RestHarmonic ChartCovariance Tod4 PairedGeometry SpinClifford SpinEnd SpatialChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

theorem kn_actual_on_one_connected_physical_round_development_the_true_induced_spacetime_Hodge_sign_is_exactly_the_pseudoscalar_sign_in_the_signed_rotating_Ernst_potential_even_when_the_rotation_vanishes
    {B:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside)
    (κ:B→M) (ss:ContMDiff CutModel STModel ∞ κ) (go:∀q,κ q∈H.outside)
    (C:ActualSpatialMetricAtlas B) (base:B) (e:OpenPartialHomeomorph B SpaceModel)
    (c:SpaceModel) (v:Tangent) (r₀ μ β d:ℝ) (r0:0≤r₀) (mp:0<μ)
    (full:e.source=univ) (scope:e.target=actualRecoveryRadialExterior c r₀)
    (ei:ContMDiffOn CutModel CutModel ∞ e.symm e.target)
    (ac:∀q,ContMDiffOn CutModel CutModel ∞ (C.chart q) (C.chart q).source)
    (ci:∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target)
    (marked:∀q,restMassActualNativeSectionPointSign H o (κ∘(C.chart q).symm) (C.chart q q)=1)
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
      (∀y∈e.target,restMassActualNativeSectionPointSign H o (κ∘e.symm) y=ε) ∧
      (∀q,b q=ε*(μ*dot3 v ((dist (e q) c)⁻¹ • (e q-c).ofLp))) ∧
      μ^2*sq3 v=1-β^2-d^2 ∧ (μ*d)^2+(μ^2)^2*sq3 v+(μ*β)^2=μ^2:=by
  intro reads native
  have reg(y:SpaceModel)(hy:y∈e.target):
      (actualChartJacobian (C.chart (e.symm y)∘e.symm) y).det≠0:=by
    let q:=e.symm y
    let ch:=C.chart q
    let J:=actualChartJacobian (ch∘e.symm) y
    let h:=C.metric q (ch q)
    have rd:=congrArg Matrix.det (reads q y ⟨hy,C.memSource q⟩).1
    have far:0<dist y c:=r0.trans_lt (show r₀<dist y c from (show y∈actualRecoveryRadialExterior c r₀ from scope ▸ hy))
    change (J.transpose*h*J).det=((μ^2/dist y c^2) • (1:SpinRealMatrix)).det at rd
    intro bad
    change J.det=0 at bad
    rw [Matrix.det_mul,bad,mul_zero,Matrix.det_smul,Matrix.det_one,mul_one] at rd
    exact (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ mp.ne') (pow_ne_zero _ far.ne'))) rd.symm
  have connected:IsPreconnected e.target:=by
    rw [scope]
    exact isPreconnected_iff_preconnectedSpace.mpr (actual_recovery_radial_exterior_preconnected c r₀ r0)
  obtain ⟨ε,unit,physical⟩:=kn_actual_a_single_global_developed_orbit_chart_has_exactly_one_true_spacetime_Hodge_handedness_on_its_whole_connected_cartesian_target_as_read_against_the_actual_stationary_field_and_the_marked_spacelike_section H o κ ss go C e base full connected ei
    (fun q=>(ac q).contMDiffAt ((C.chart q).open_source.mem_nhds (C.memSource q)))
    (fun q=>(ci q).contMDiffAt ((C.chart q).open_target.mem_nhds ((C.chart q).map_source (C.memSource q)))) marked reg
  have facts(y:SpaceModel)(hy:y∈e.target):
      ε*b (e.symm y)=μ*dot3 v ((dist y c)⁻¹ • (y-c).ofLp) ∧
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
    obtain ⟨O,_,om,_,_,law⟩:=native q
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

    have row:=angle.1
    rw [(physical y hy).2] at row
    exact ⟨row,total.2⟩
  have mem(q:B):q∈e.source:=full.symm ▸ mem_univ q
  refine ⟨ε,unit,fun y hy=>(physical y hy).1,?_,(facts (e base) (e.map_source (mem base))).2⟩
  intro q
  have ans:= (facts (e q) (e.map_source (mem q))).1
  rw [e.left_inv (mem q)] at ans
  rcases unit with p|p
  · rw [p,one_mul] at ans ⊢
    exact ans
  · rw [p,neg_one_mul] at ans ⊢
    linarith only [ans]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_on_one_connected_physical_round_development_the_true_induced_spacetime_Hodge_sign_is_exactly_the_pseudoscalar_sign_in_the_signed_rotating_Ernst_potential_even_when_the_rotation_vanishes
