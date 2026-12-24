import _native_ldh_flux_15.C30RSeatFluxOriginalFixedChartCurrent
import integration_tod3.RestActualPhysicalSphereFluxLimits

/-! The actual whole coordinate spheres in one marked ADM chart, with
their actual Euclidean angular measure. The normal is the original metric
normal transported to the same Gauss frame. The angular frame can be
selected pointwise because strong measurability follows from the fixed
physical coordinate density, not from measurability of that selection. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Metric Matrix Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry
open EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff
noncomputable section
set_option autoImplicit false

theorem the_original_Euclidean_unit_sphere_angle_has_the_required_three_real_unit_slots
    (dir:GraphUnitSphere):dot3 dir.val.ofLp dir.val.ofLp=1 := by
  have u:=rest_actual_unit_direction_sumSquares dir
  simp only [Fin.sum_univ_three] at u
  simp only [dot3,Fin.sum_univ_three]
  nlinarith only [u]

def actualC30RWholeCoordinateSphereFrame (dir:GraphUnitSphere):SpinRealMatrix:=
  Classical.choose (every_true_unit_direction_supplies_a_native_spherical_frame_without_any_continuous_choice_of_its_two_angular_legs
    dir.val.ofLp (the_original_Euclidean_unit_sphere_angle_has_the_required_three_real_unit_slots dir))

theorem actualC30RWholeCoordinateSphereFrame_rows (dir:GraphUnitSphere) :
    (actualC30RWholeCoordinateSphereFrame dir).transpose*(actualC30RWholeCoordinateSphereFrame dir)=1 ∧
      ∀i,dir.val i=actualC30RWholeCoordinateSphereFrame dir i 0 := by
  obtain ⟨h,read⟩:=Classical.choose_spec
    (every_true_unit_direction_supplies_a_native_spherical_frame_without_any_continuous_choice_of_its_two_angular_legs
      dir.val.ofLp (the_original_Euclidean_unit_sphere_angle_has_the_required_three_real_unit_slots dir))
  exact ⟨h,fun i=>(read i).symm⟩

theorem the_actual_radii_of_the_whole_original_coordinate_spheres_escape_uniformly_in_all_physical_sphere_labels
    {I:Type*} {base:Filter I} (r:I→ℝ) (far:Tendsto r base atTop) :
    Tendsto (fun j:I×GraphUnitSphere=>‖r j.1 • j.2.val‖) (base ×ˢ (⊤:Filter GraphUnitSphere)) atTop := by
  have rt:Tendsto (fun j:I×GraphUnitSphere=>r j.1) (base ×ˢ (⊤:Filter GraphUnitSphere)) atTop:=far.comp tendsto_fst
  apply rt.congr'
  filter_upwards [rt.eventually_gt_atTop 0] with j rp
  have d : dist j.2.val (0:SpaceModel) = 1 := j.2.property
  have h:‖j.2.val‖=1:=by simpa only [dist_zero_right] using d
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,h,mul_one]

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
variable {t R:M→ℝ} {E Z:RestActualSpatialDivergenceField A}

def actualC30RWholeCoordinateSphereGaussNormal (A:ActualSpatialMetricAtlas M) (a:M) (r:ℝ) (dir:GraphUnitSphere):V3:=
  let y:=r • dir.val
  originalSelectedHarmonicTriad A (A.chart a) y *ᵥ actualC30RNativeSphereOutwardUnitFrame (A.metric a y) dir.val.ofLp

theorem the_true_full_original_coordinate_sphere_at_a_fixed_radius_supplies_its_unit_Gauss_normal_and_measured_scalar_flux_without_a_measurability_hypothesis
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (a:M) (r:ℝ) (L:SpaceModel→ℝ)
    (v w:GraphUnitSphere→ℝ) (vc:Continuous v) (wc:Continuous w)
    (inside:∀dir:GraphUnitSphere,r • dir.val∈(A.chart a).target)
    (hs:∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (hp:∀p y,y∈(A.chart p).target→∀z:Tangent,z≠0→0<spinPhysicalQuadratic (A.metric p y) z)
    (ts:restActualSpatialWrittenSmooth A t) (Ls:ContDiffOn ℝ ∞ L (A.chart a).target) :
    let y:=fun dir:GraphUnitSphere=>r • dir.val
    let q:=fun dir=>(A.chart a).symm (y dir)
    let g:=originalSelectedHarmonicMetric A (A.chart a)
    let Q:=fun dir=>(originalSelectedHarmonicTriad A (A.chart a) (y dir)).transpose
    let n:=actualC30RWholeCoordinateSphereGaussNormal A a r
    let area:=fun dir=>‖y dir‖^2*restMassNativeSphereTangentGramArea (g (y dir)) (actualC30RWholeCoordinateSphereFrame dir)
    let err:=fun dir=>dot3 (n dir) (testCurrent (G.S (q dir)) (G.fE (q dir)) (G.X (q dir)) (G.b (q dir)) (v dir) (w dir))-
      2*dot3 (Q dir *ᵥ n dir) (actualNativeFrameD g L (y dir))
    (∀dir,sq3 (n dir)=1) ∧ Continuous (fun dir=>area dir*err dir) ∧
    AEStronglyMeasurable (fun dir=>area dir*err dir) (volume : Measure SpaceModel).toSphere := by
  intro y q g Q n area err
  have yc:Continuous y:=by
    let rad : GraphUnitSphere → ℝ := fun _ => r
    have a : Continuous rad := continuous_const
    have b : Continuous (fun d : GraphUnitSphere => (d:SpaceModel)) := continuous_subtype_val
    change Continuous (rad • (fun d : GraphUnitSphere => (d:SpaceModel)))
    exact a.smul b
  have wvec:Continuous (fun dir:GraphUnitSphere=>dir.val.ofLp):=continuous_pi fun i=>
    (PiLp.continuous_apply 2 (fun _ :Ix3=>ℝ) i).comp continuous_subtype_val
  have wne (dir:GraphUnitSphere):dir.val.ofLp≠(0:V3):=by
    intro h
    have row:=the_original_Euclidean_unit_sphere_angle_has_the_required_three_real_unit_slots dir
    rw [h] at row
    simp [dot3] at row
  have marked (dir:GraphUnitSphere):A.metric a (y dir)=g (y dir):=
    (the_actual_chosen_Gauss_current_in_one_fixed_native_chart_is_exactly_its_own_switched_pair_of_smooth_physical_coordinate_fields
      G a (y dir) (inside dir) (v dir) (w dir)
      (hs (q dir) _ ((A.chart (q dir)).map_source (A.memSource (q dir))))
      (hp (q dir) _ ((A.chart (q dir)).map_source (A.memSource (q dir))))
      (hs a _ (inside dir)) (hp a _ (inside dir))).1
  have sq (dir:GraphUnitSphere):sq3 (n dir)=1:=by
    obtain ⟨h,_,_⟩:=a_true_harmonic_spherical_conormal_transports_to_the_exact_old_Gauss_frame_with_unit_norm_and_the_same_outgoing_value
      (A.metric (q dir) (A.chart (q dir) (q dir))) (A.metric a (y dir))
      (originalSelectedHarmonicJacobian A (A.chart a) (y dir))
      (hs (q dir) _ ((A.chart (q dir)).map_source (A.memSource (q dir))))
      (hp (q dir) _ ((A.chart (q dir)).map_source (A.memSource (q dir))))
      (hs a _ (inside dir)) (hp a _ (inside dir)) (marked dir) dir.val.ofLp
      (the_original_Euclidean_unit_sphere_angle_has_the_required_three_real_unit_slots dir) r
    change sq3 (originalSelectedHarmonicTriad A (A.chart a) (y dir) *ᵥ
      actualC30RNativeSphereOutwardUnitFrame (A.metric a (y dir)) dir.val.ofLp)=1
    unfold originalSelectedHarmonicTriad
    change sq3 ((actualSpinCoframe (A.metric (q dir) (A.chart (q dir) (q dir))) *
      originalSelectedHarmonicJacobian A (A.chart a) (y dir) * actualSpinFrame (g (y dir))) *ᵥ
      actualC30RNativeSphereOutwardUnitFrame (A.metric a (y dir)) dir.val.ofLp)=1
    rw [←marked dir]
    exact h
  have sphereC:=the_actual_outgoing_scalar_difference_has_a_continuous_weighted_density_on_each_true_spherical_family_in_its_one_native_end_chart
    G a y (fun dir=>dir.val.ofLp) actualC30RWholeCoordinateSphereFrame (fun _=>r) v w L inside yc wvec continuous_const vc wc
    wne (fun dir=>(actualC30RWholeCoordinateSphereFrame_rows dir).1) (fun dir=>(actualC30RWholeCoordinateSphereFrame_rows dir).2) hs hp ts Ls
  have radius (dir:GraphUnitSphere):‖y dir‖^2=r^2:=by
    have d : dist dir.val (0:SpaceModel) = 1 := dir.property
    have h:‖dir.val‖=1:=by simpa only [dist_zero_right] using d
    change ‖r • dir.val‖^2=r^2
    rw [norm_smul,Real.norm_eq_abs,h,mul_one,sq_abs]
  have weighted (dir:GraphUnitSphere):area dir*err dir=
      r^2*restMassNativeSphereTangentGramArea (A.metric a (y dir)) (actualC30RWholeCoordinateSphereFrame dir)*err dir:=by
    unfold area
    rw [radius,←marked dir]
  have cont:Continuous (fun dir=>area dir*err dir):=by
    rw [funext weighted]
    exact sphereC
  exact ⟨sq,cont,cont.aestronglyMeasurable⟩

#print axioms the_actual_radii_of_the_whole_original_coordinate_spheres_escape_uniformly_in_all_physical_sphere_labels
#print axioms the_true_full_original_coordinate_sphere_at_a_fixed_radius_supplies_its_unit_Gauss_normal_and_measured_scalar_flux_without_a_measurability_hypothesis
end
end EMClassification.Tod3.C30RSeatFlux
