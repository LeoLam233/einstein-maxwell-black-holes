import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_IMMERSION_MEAN_CURVATURE_OF_THE_SINGLE_TRUE_SECTION_IS_UNCHANGED_WHEN_ITS_ORBIT_HODGE_MARK_REVERSES_ONE_SPATIAL_AXIS_AND_THE_FUTURE_NORMAL_IS_KEPT_M115
import TOD2_FORWARD_KN_ACTUAL_AN_ACTUAL_SMOOTH_PHYSICAL_IMMERSION_READS_THE_NORMAL_AND_EVERY_SOURCE_TANGENT_IN_ITS_GENUINE_AMBIENT_CHART_WITH_THE_UNALTERED_METRIC_AND_ORIGINAL_KILLING_CONTRACTION_M112
import integration_tod3.RestActualPhysicalGraphNativeMetricPositive
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford RestHarmonic ChartCovariance StationaryRicci
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation "E" => SpaceTimeModel
variable {M Q:Type*} [TopologicalSpace M] [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace SpaceModel Q]
  [IsManifold STModel ∞ M]

theorem kn_actual_the_single_physical_horizontal_immersion_keeps_its_true_maximal_gauge_when_its_spatial_mark_is_chosen_to_register_the_same_original_Hodge_orientation
    (B:MetricField M) (sb:∀a:M,∀u v:TVec a,B a u v=B a v u) (κ:Q→M) (smooth:ContMDiff CutModel STModel ∞ κ)
    (ν:(a:Q)→TVec (κ a)) (orth:∀a:Q,∀u:TangentSpace CutModel a,B (κ a) (ν a) (mfderiv CutModel STModel κ a u)=0)
    (sp:∀a:Q,∀u:TangentSpace CutModel a,u≠0→0<B (κ a) (mfderiv CutModel STModel κ a u) (mfderiv CutModel STModel κ a u))
    (e a:OpenPartialHomeomorph Q SpaceModel) (q:Q) (eq:q∈e.source) (choose:a=e∨a=knActualReflectedPhysicalOrbitChart e)
    (ec:ContMDiffOn CutModel NativeSpaceModel ∞ e e.source) (ei:ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target):
    let p:=κ q
    let χ:=extChartAt STModel p
    let g:=coordTensor B p
    let j:=χ∘κ
    let n:=fun v:Q=>chartForward p (κ v) (ν v)
    MetricConnectionAt g (χ p) →
    actualGraphImmersionMaximalGauge g (j∘a.symm) (n∘a.symm) (a q)=
      actualGraphImmersionMaximalGauge g (j∘e.symm) (n∘e.symm) (e q):=by
  intro p χ g j n gm
  rcases choose with rfl|rfl
  · rfl
  let k:=κ∘e.symm
  let y:=e q
  have yy:e.symm y=q:=e.left_inv eq
  have ky:k y=p:=congrArg κ yy
  have yl:y∈e.target:=e.map_source eq
  have ie:ContMDiffAt NativeSpaceModel CutModel ∞ e.symm y:=(ei y yl).contMDiffAt (e.open_target.mem_nhds yl)
  have kd:ContMDiffAt NativeSpaceModel STModel ∞ k y:=smooth.contMDiffAt.comp y ie
  have src:k y∈χ.source:=by rw [ky];exact mem_extChartAt_source p
  have cd:ContMDiffAt STModel NativeSpaceTimeModel ∞ χ (k y):=by
    have ch:ContMDiffOn STModel NativeSpaceTimeModel ∞ χ χ.source:=by
      simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt:ContMDiffOn STModel NativeSpaceTimeModel ∞ (extChartAt STModel p) (chartAt E p).source)
    exact (ch _ src).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds src)
  have jd:ContDiffAt ℝ ∞ (j∘e.symm) y:=contMDiffAt_iff_contDiffAt.mp (cd.comp y kd)
  have nj:∀u:SpaceModel,chartB g ((j∘e.symm) y) ((n∘e.symm) y) (fderiv ℝ (j∘e.symm) y u)=0:=by
    intro u
    have id:=( kn_actual_charting_one_genuine_immersion_preserves_the_physical_normal_slot_against_every_true_tangent_and_the_whole_Killing_column_in_any_source_dimension B k y p src (kd.mdifferentiableAt (by simp)) (ν (e.symm y))).2 u
    change chartB (coordTensor B p) (χ (k y)) (chartForward p (k y) (ν (e.symm y))) (fderiv ℝ (χ∘k) y u)=0
    rw [id]
    change B (κ (e.symm y)) _ (mfderiv NativeSpaceModel STModel (κ∘e.symm) y u)=0
    have chain:mfderiv NativeSpaceModel STModel (κ∘e.symm) y=(mfderiv CutModel STModel κ (e.symm y)).comp (mfderiv NativeSpaceModel CutModel e.symm y):=
      mfderiv_comp y (smooth.contMDiffAt.mdifferentiableAt (by simp)) (ie.mdifferentiableAt (by simp))
    have onU:=congrArg (fun J:TangentSpace NativeSpaceModel y→L[ℝ]TVec (κ (e.symm y))=>J (show TangentSpace NativeSpaceModel y from u)) chain
    exact (congrArg (fun w:TVec (κ (e.symm y))=>B (κ (e.symm y)) (ν (e.symm y)) w) onU).trans (orth _ _)
  have det:=rest_mass_actual_native_chart_det_positive_of_same_spacelike_graph κ B e y yl smooth ec ei sb sp
  have jac:fderiv ℝ (j∘e.symm) y=(chartForward p (k y)).comp (mfderiv NativeSpaceModel STModel k y):=by
    change fderiv ℝ (χ∘k) y=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp y (cd.mdifferentiableAt (by simp)) (kd.mdifferentiableAt (by simp))]
    rfl
  have gram:actualGraphImmersionNativeH g (j∘e.symm) y=restMassActualNativeSpatialSectionPull k B y:=by
    ext i b
    change chartB g (χ (k y)) (fderiv ℝ (j∘e.symm) y (endUnitAxis i)) (fderiv ℝ (j∘e.symm) y (endUnitAxis b))=_
    rw [jac]
    let J:=mfderiv NativeSpaceModel STModel k y
    change chartB (coordTensor B p) (χ (k y)) (chartForward p (k y) (J (endUnitAxis i))) (chartForward p (k y) (J (endUnitAxis b)))=B (k y) (J (endUnitAxis i)) (J (endUnitAxis b))
    rw [chartB_read_right,chartBackward_forward] <;> exact src
  apply kn_actual_the_original_spacelike_section_has_the_same_true_immersion_mean_curvature_in_its_own_spatial_coordinates_and_in_the_signed_Hodge_chart_with_the_original_normal_unchanged e q g j n
  · change MetricConnectionAt g (χ (k y));rw [ky];exact gm
  · exact jd
  · exact nj
  · rw [gram];exact det.ne'
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_single_physical_horizontal_immersion_keeps_its_true_maximal_gauge_when_its_spatial_mark_is_chosen_to_register_the_same_original_Hodge_orientation
