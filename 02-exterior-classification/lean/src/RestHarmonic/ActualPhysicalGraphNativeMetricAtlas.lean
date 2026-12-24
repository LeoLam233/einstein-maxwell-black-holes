import integration_tod3.RestActualPhysicalGraphNativeMetricPositive

/-! A physical 3D metric atlas constructed from one genuine smooth
spacelike section. It allows registering a specified compatible
far chart without changing any metric or choosing a new graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Y]

theorem rest_mass_actual_native_chart_transition_cinfty
    (p q : OpenPartialHomeomorph Y SpaceModel) (x : Y)
    (hx : x∈p.source∩q.source)
    (cp : ContMDiffOn NativeSpaceModel CutModel ∞ p.symm p.target)
    (cq : ContMDiffOn CutModel NativeSpaceModel ∞ q q.source) :
    ContDiffAt ℝ ∞ (q ∘ p.symm) (p x) := by
  let U := p.target∩p.symm ⁻¹' q.source
  have Uo : IsOpen U := p.symm.continuousOn.isOpen_inter_preimage p.open_target q.open_source
  have xU : p x∈U := by
    refine ⟨p.map_source hx.1,?_⟩
    change p.symm (p x)∈q.source
    rw [p.left_inv hx.1]
    exact hx.2
  have C : ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ (q ∘ p.symm) U :=
    cq.comp (cp.mono inter_subset_left) (fun y hy=>hy.2)
  exact contMDiffAt_iff_contDiffAt.mp ((C _ xU).contMDiffAt (Uo.mem_nhds xU))

def restMassActualNativeMetricAtlasOfSpacelikeGraph
    (s : Y→M) (sC : ContMDiff CutModel STModel ∞ s) (B : MetricField M) (BC : SmoothTwoTensor B)
    (sym : ∀ q u v,B q u v=B q v u)
    (spacelike : ∀ q : Y,∀ u : TangentSpace CutModel q,u≠0→0<
      B (s q) (mfderiv CutModel STModel s q u) (mfderiv CutModel STModel s q u))
    (chart : Y→OpenPartialHomeomorph Y SpaceModel) (mem : ∀ p,p∈(chart p).source)
    (fC : ∀ p,ContMDiffOn CutModel NativeSpaceModel ∞ (chart p) (chart p).source)
    (iC : ∀ p,ContMDiffOn NativeSpaceModel CutModel ∞ (chart p).symm (chart p).target) :
    ActualSpatialMetricAtlas Y := by
  let read := fun p=>restMassActualNativeSpatialSectionPull (s ∘ (chart p).symm) B
  have ts (p : Y) : ContMDiffOn NativeSpaceModel STModel ∞
      (s ∘ (chart p).symm) (chart p).target := sC.comp_contMDiffOn (iC p)
  have tr (p q x : Y) (hx : x∈(chart p).source∩(chart q).source) :
      DifferentiableAt ℝ ((chart q) ∘ (chart p).symm) (chart p x) :=
    (rest_mass_actual_native_chart_transition_cinfty (chart p) (chart q) x hx (iC p) (fC q)).differentiableAt (by simp)
  refine {
    chart := chart
    memSource := mem
    metric := read
    metricPositive := fun p x hx=>rest_mass_actual_native_chart_det_positive_of_same_spacelike_graph
      s B (chart p) x hx sC (fC p) (iC p) sym spacelike
    metricSmooth := fun p i j=>rest_mass_actual_native_section_pull_smooth_of_actual_tensor
      (s ∘ (chart p).symm) B BC (chart p).target (chart p).open_target (ts p) i j
    transitionDiff := tr
    metricTransition := ?_ }
  intro p q x hx
  exact rest_mass_actual_native_section_metric_overlap_from_actual_maps
    s B (chart p) (chart q) x hx
    ((ts p _ ((chart p).map_source hx.1)).contMDiffAt ((chart p).open_target.mem_nhds ((chart p).map_source hx.1)))
    ((ts q _ ((chart q).map_source hx.2)).contMDiffAt ((chart q).open_target.mem_nhds ((chart q).map_source hx.2)))
    (tr p q x hx)

def restMassActualNativeIntrinsicOpenChart (p : Y) : OpenPartialHomeomorph Y SpaceModel where
  toPartialEquiv := extChartAt CutModel p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt p
  continuousOn_invFun := continuousOn_extChartAt_symm p

variable [IsManifold CutModel ∞ Y]

theorem rest_mass_actual_native_metric_atlas_registers_prescribed_far_chart
    (s : Y→M) (sC : ContMDiff CutModel STModel ∞ s) (B : MetricField M) (BC : SmoothTwoTensor B)
    (sym : ∀ q u v,B q u v=B q v u)
    (spacelike : ∀ q : Y,∀ u : TangentSpace CutModel q,u≠0→0<
      B (s q) (mfderiv CutModel STModel s q u) (mfderiv CutModel STModel s q u))
    (p : Y) (e : OpenPartialHomeomorph Y SpaceModel) (he : p∈e.source)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target) :
    ∃ A : ActualSpatialMetricAtlas Y,
      A.chart p=e ∧
      (∀ q,A.metric q=restMassActualNativeSpatialSectionPull (s ∘ (A.chart q).symm) B) ∧
      (∀ q,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart q) (A.chart q).source) ∧
      (∀ q,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q).target) ∧
      (∀ q₁ q₂ x,x∈(A.chart q₁).source∩(A.chart q₂).source→
        ContDiffAt ℝ ∞ (fun y=>(A.chart q₂) ((A.chart q₁).symm y)) (A.chart q₁ x)) := by
  classical
  let c : Y→OpenPartialHomeomorph Y SpaceModel := fun q=>if q=p then e else restMassActualNativeIntrinsicOpenChart q
  have M (q : Y) : q∈(c q).source := by
    by_cases E : q=p
    · subst q
      change p∈(if p=p then e else restMassActualNativeIntrinsicOpenChart p).source
      rwa [ite_eq_left rfl]
    · change q∈(if q=p then e else restMassActualNativeIntrinsicOpenChart q).source
      rw [ite_eq_right E]
      exact mem_extChartAt_source q
  have cc (q : Y) : ContMDiffOn CutModel NativeSpaceModel ∞ (c q) (c q).source := by
    by_cases E : q=p
    · have eq : c q=e := ite_eq_left E
      rwa [eq]
    · have eq : c q=restMassActualNativeIntrinsicOpenChart q := ite_eq_right E
      rw [eq]
      change ContMDiffOn CutModel NativeSpaceModel ∞ (extChartAt CutModel q) (extChartAt CutModel q).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
  have ci (q : Y) : ContMDiffOn NativeSpaceModel CutModel ∞ (c q).symm (c q).target := by
    change ContMDiffOn NativeSpaceModel CutModel ∞ (if q=p then e else restMassActualNativeIntrinsicOpenChart q).symm
      (if q=p then e else restMassActualNativeIntrinsicOpenChart q).target
    by_cases E : q=p
    · rwa [ite_eq_left E]
    · rw [ite_eq_right E]
      exact contMDiffOn_extChartAt_symm q
  let A := restMassActualNativeMetricAtlasOfSpacelikeGraph s sC B BC sym spacelike c M cc ci
  have fit : A.chart p=e := ite_eq_left rfl
  refine ⟨A,fit,fun _=>rfl,cc,ci,?_⟩
  intro q₁ q₂ x hx
  exact rest_mass_actual_native_chart_transition_cinfty _ _ x hx (ci q₁) (cc q₂)

#print axioms rest_mass_actual_native_chart_transition_cinfty
#print axioms restMassActualNativeMetricAtlasOfSpacelikeGraph
#print axioms rest_mass_actual_native_metric_atlas_registers_prescribed_far_chart
end
end EMClassification.Tod3.RestHarmonic
