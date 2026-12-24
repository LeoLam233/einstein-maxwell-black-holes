import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_FORWARD_GRAM_OF_THE_ORIGINAL_MASS_SHELL_DEVELOPMENT_AUTOMATICALLY_NORMALIZES_THE_ENTIRE_INVERSE_NATIVE_SPATIAL_METRIC_ON_ITS_OWN_IMAGE_M77
import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CONFORMAL_MAXIMAL_SECTION_WRITES_ITS_TRUE_DEVELOPED_SHIFT_DIRECTLY_FROM_THE_SAME_SPACETIME_METRIC_STATIONARY_GENERATOR_AND_INVERSE_CONE_CHART_M62
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 PairedGeometry SpatialChartCovariance SpinClifford
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
variable {B M:Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_a_single_original_full_shell_chart_and_a_native_section_chart_generate_the_same_Euclidean_metric_and_stationary_mixed_field_on_their_entire_actual_overlap
    (e a:OpenPartialHomeomorph B SpaceModel) (src:e.source=univ)
    (ef:ContMDiffOn CutModel CutModel ∞ e e.source) (ei:ContMDiffOn CutModel CutModel ∞ e.symm e.target)
    (af:ContMDiffOn CutModel CutModel ∞ a a.source) (ai:ContMDiffOn CutModel CutModel ∞ a.symm a.target)
    (sect:B→M) (G:MetricField M) (T:(x:M)→TVec x) (u:B→ℝ) (g:SpatialCov2)
    (sd:∀x,MDifferentiableAt CutModel STModel sect x):
    let V:=e.target∩(e.symm ⁻¹' a.source)
    let f:=a∘e.symm
    let Y:=e∘a.symm
    let P:=sect∘a.symm
    let Q:=sect∘e.symm
    let ua:=u∘a.symm
    let Z:=knActualDevelopedOriginalSpatialShift Q G T (u∘e.symm)
    (∀x∈a.target,(actualNativeSpatialJacobian Y x).transpose*actualNativeSpatialJacobian Y x=g x) →
    IsOpen V ∧ MapsTo f V a.target ∧ ContDiffOn ℝ ∞ f V ∧
    ∀y∈V,actualCoordinatePull f g y=1 ∧ (Z y).ofLp=
      actualRecoveryCovectorPull f (actualRecoveryConformalCovector ua (knActualNativeMapOneform P (fun w=>G w (T w)))) y:=by
  intro V f Y P Q ua Z gram
  have vo:IsOpen V:=e.symm.continuousOn.isOpen_inter_preimage e.open_target a.open_source
  have ft:MapsTo f V a.target:=fun _ hy=>a.map_source hy.2
  have fs:ContDiffOn ℝ ∞ f V:=by
    intro y hy
    have w:=((af.contMDiffAt (a.open_source.mem_nhds hy.2)).comp y (ei.contMDiffAt (e.open_target.mem_nhds hy.1)))
    exact (contMDiffAt_iff_contDiffAt.mp w).contDiffWithinAt
  refine ⟨vo,ft,fs,?_⟩
  intro y hy
  have fd:DifferentiableAt ℝ f y:=(fs.contDiffAt (vo.mem_nhds hy)).differentiableAt (by simp)
  have back:a.symm (f y)=e.symm y:=a.left_inv hy.2
  have ag:=ai.contMDiffAt (a.open_target.mem_nhds (ft hy))
  have es:a.symm (f y)∈e.source:=by rw [src];exact mem_univ _
  have ys:ContMDiffAt CutModel CutModel ∞ Y (f y):=(ef.contMDiffAt (e.open_source.mem_nhds es)).comp (f y) ag
  have inv:Y∘f=ᶠ[𝓝 y]id:=(vo.eventually_mem hy).mono (fun x hx=>by
    change e (a.symm (a (e.symm x)))=x
    rw [a.left_inv hx.2,e.right_inv hx.1])
  have germ:Q=ᶠ[𝓝 y](P∘f):=(vo.eventually_mem hy).mono (fun x hx=>by
    change sect (e.symm x)=sect (a.symm (a (e.symm x)))
    rw [a.left_inv hx.2])
  have pd:MDifferentiableAt CutModel STModel P (f y):=(sd _).comp (f y) (ag.mdifferentiableAt (by simp))
  refine ⟨kn_actual_the_same_physical_developments_forward_Gram_computes_its_entire_inverse_coordinate_metric_in_the_true_shell_without_a_second_isometry_assumption Y f g y ((contMDiffAt_iff_contDiffAt.mp ys).differentiableAt (by simp)) fd inv (gram _ (ft hy)),?_⟩
  exact kn_actual_a_developed_original_cylindrical_section_measures_its_Euclidean_shift_from_the_one_original_metric_time_row_without_a_field_identification P Q G T f ua (u∘e.symm) y pd fd germ (congrArg u back.symm)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_original_full_shell_chart_and_a_native_section_chart_generate_the_same_Euclidean_metric_and_stationary_mixed_field_on_their_entire_actual_overlap
