import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART
import TOD2_FORWARD_KN_ACTUAL_AN_ACTUAL_SMOOTH_PHYSICAL_IMMERSION_READS_THE_NORMAL_AND_EVERY_SOURCE_TANGENT_IN_ITS_GENUINE_AMBIENT_CHART_WITH_THE_UNALTERED_METRIC_AND_ORIGINAL_KILLING_CONTRACTION_M112
import integration_tod3.RestActualPhysicalGraphNativeMetricPositive
import integration_tod3.SpinActualPhysicalTransitionChain

/-! An arbitrarily nonlinear genuine orbit rechart, including the whole
Cartesian room of a marked original end, preserves the scalar shape trace
of the original physical immersion. There is no newly chosen normal or
PDE. The acceleration of the coordinate change is tangent, by the already
checked spatial rechart theorem. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford RestHarmonic ChartCovariance StationaryRicci
open scoped Topology ContDiff Manifold Matrix
noncomputable section

private theorem actual_native_maximal_gauge_reads_only_the_germ_of_the_true_immersion_and_its_normal_value
    (G : Cov2) {j j' n n' : SpaceModel → SpaceTimeModel} {x : SpaceModel}
    (same : j =ᶠ[𝓝 x] j') (normal : n x=n' x) :
    actualGraphImmersionMaximalGauge G j n x=actualGraphImmersionMaximalGauge G j' n' x := by
  have val := same.eq_of_nhds
  have first : fderiv ℝ j x=fderiv ℝ j' x := same.fderiv_eq
  have fields : fderiv ℝ j =ᶠ[𝓝 x] fderiv ℝ j' := same.fderiv
  have second : fderiv ℝ (fderiv ℝ j) x=fderiv ℝ (fderiv ℝ j') x := fields.fderiv_eq
  have h : actualGraphImmersionNativeH G j x=actualGraphImmersionNativeH G j' x := by
    ext i k
    unfold actualGraphImmersionNativeH immersionMetric
    rw [val,first]
  have S : immersionSecond G j x=immersionSecond G j' x := by
    unfold immersionSecond
    rw [val,first,second]
  have k : actualGraphImmersionNativeK G j n x=actualGraphImmersionNativeK G j' n' x := by
    ext i h
    unfold actualGraphImmersionNativeK actualGraphImmersionNativeKField
    rw [val,normal,S]
  unfold actualGraphImmersionMaximalGauge
  rw [h,k]

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel Q] [IsManifold STModel ∞ M]

theorem kn_actual_the_original_spacelike_section_and_its_own_normal_keep_their_true_maximal_gauge_in_two_arbitrary_genuine_smooth_orbit_charts_at_the_same_original_event
    (B : MetricField M) (sym : ∀ p : M,∀ u v : TVec p,B p u v=B p v u)
    (κ : Q → M) (smooth : ContMDiff CutModel STModel ∞ κ) (ν : ∀ q : Q,TVec (κ q))
    (orth : ∀ q (v : TangentSpace CutModel q),B (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0)
    (pos : ∀ q (v : TangentSpace CutModel q),v≠0 →
      0<B (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v))
    (e a : OpenPartialHomeomorph Q SpaceModel) (q : Q) (he : q∈e.source) (ha : q∈a.source)
    (ec : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (ac : ContMDiffOn CutModel NativeSpaceModel ∞ a a.source)
    (ei : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (ai : ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target) :
    let p := κ q
    let χ := extChartAt STModel p
    let G := coordTensor B p
    let j := χ ∘ κ
    let n := fun w : Q => chartForward p (κ w) (ν w)
    MetricConnectionAt G (χ p) →
    actualGraphImmersionMaximalGauge G (j ∘ a.symm) (n ∘ a.symm) (a q) =
      actualGraphImmersionMaximalGauge G (j ∘ e.symm) (n ∘ e.symm) (e q) := by
  intro p χ G j n Gp
  let x := a q
  let y := e q
  let F := e ∘ a.symm
  let W := a ∘ e.symm
  let U := a.target ∩ a.symm ⁻¹' e.source
  have xe : a.symm x=q := a.left_inv ha
  have ye : e.symm y=q := e.left_inv he
  have xt : x∈a.target := a.map_source ha
  have yt : y∈e.target := e.map_source he
  have fx : F x=y := congrArg (fun z : Q => e z) xe
  have Uo : IsOpen U := a.continuousOn_symm.isOpen_inter_preimage a.open_target e.open_source
  have xu : x∈U := ⟨xt,by
    change a.symm x∈e.source
    rw [xe]
    exact he⟩
  have near : ∀ᶠ z in 𝓝 x,z∈U := Uo.eventually_mem xu
  have same (g : Q→SpaceTimeModel) : (g∘e.symm)∘F =ᶠ[𝓝 x] g∘a.symm := by
    filter_upwards [near] with z hz
    change g (e.symm (e (a.symm z)))=g (a.symm z)
    rw [e.left_inv hz.2]
  have backward : W∘F =ᶠ[𝓝 x] id := by
    filter_upwards [near] with z hz
    change a (e.symm (e (a.symm z)))=z
    rw [e.left_inv hz.2,a.right_inv hz.1]
  have eiAt : ContMDiffAt NativeSpaceModel CutModel ∞ e.symm y :=
    ei.contMDiffAt (e.open_target.mem_nhds yt)
  have aiAt : ContMDiffAt NativeSpaceModel CutModel ∞ a.symm x :=
    ai.contMDiffAt (a.open_target.mem_nhds xt)
  have feAt : ContMDiffAt CutModel NativeSpaceModel ∞ e (a.symm x) := by
    rw [xe];exact ec.contMDiffAt (e.open_source.mem_nhds he)
  have fwAt : ContMDiffAt CutModel NativeSpaceModel ∞ a (e.symm y) := by
    rw [ye];exact ac.contMDiffAt (a.open_source.mem_nhds ha)
  have fC : ContDiffAt ℝ ∞ F x := contMDiffAt_iff_contDiffAt.mp (feAt.comp x aiAt)
  have wC : ContDiffAt ℝ ∞ W y := contMDiffAt_iff_contDiffAt.mp (fwAt.comp y eiAt)
  have dF := fC.differentiableAt (by simp)
  have dW : DifferentiableAt ℝ W (F x) := fx.symm ▸ wC.differentiableAt (by simp)
  have d1 : fderiv ℝ (W∘F) x=ContinuousLinearMap.id ℝ SpaceModel :=
    backward.fderiv_eq.trans (hasFDerivAt_id x).fderiv
  have inv : (fderiv ℝ W (F x)).comp (fderiv ℝ F x)=ContinuousLinearMap.id ℝ SpaceModel :=
    (dW.hasFDerivAt.comp x dF.hasFDerivAt).fderiv.symm.trans d1
  have mat : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
    change LinearMap.toMatrix _ _ (LinearMap.id : SpaceModel→ₗ[ℝ]SpaceModel)=1
    exact LinearMap.toMatrix_id _
  have mul : actualSpatialTransferMatrix (fderiv ℝ W (F x))*
      actualSpatialTransferMatrix (fderiv ℝ F x)=1 := by
    rw [←actual_spatial_transfer_comp,inv,mat]
  have nondeg : (actualSpatialJacobian F x).det≠0 := by
    have h := congrArg Matrix.det mul
    rw [Matrix.det_mul,Matrix.det_one] at h
    change (actualSpatialTransferMatrix (fderiv ℝ F x)).det≠0
    intro z
    rw [z,mul_zero] at h
    exact zero_ne_one h
  let v := κ ∘ e.symm
  have vp : v y=p := congrArg κ ye
  have vC : ContMDiffAt NativeSpaceModel STModel ∞ v y := smooth.contMDiffAt.comp y eiAt
  have χsrc : v y∈χ.source := by rw [vp];exact mem_extChartAt_source p
  have χC : ContMDiffAt STModel NativeSpaceTimeModel ∞ χ (v y) := by
    have cc : ContMDiffOn STModel NativeSpaceTimeModel ∞ χ χ.source := by
      simpa only [χ,extChartAt_source] using
        (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
          (extChartAt STModel p) (chartAt SpaceTimeModel p).source)
    exact cc.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds χsrc)
  have jC : ContDiffAt ℝ ∞ (j∘e.symm) y := contMDiffAt_iff_contDiffAt.mp (χC.comp y vC)
  have right : ∀ u : SpaceModel,
      chartB G ((j∘e.symm) y) ((n∘e.symm) y) (fderiv ℝ (j∘e.symm) y u)=0 := by
    intro u
    have id := (kn_actual_charting_one_genuine_immersion_preserves_the_physical_normal_slot_against_every_true_tangent_and_the_whole_Killing_column_in_any_source_dimension
      B v y p χsrc (vC.mdifferentiableAt (by simp)) (ν (e.symm y))).2 u
    change chartB (coordTensor B p) (χ (v y)) (chartForward p (v y) (ν (e.symm y)))
      (fderiv ℝ (χ∘v) y u)=0
    rw [id]
    change B (κ (e.symm y)) _ (mfderiv NativeSpaceModel STModel (κ∘e.symm) y u)=0
    rw [mfderiv_comp y (smooth.contMDiffAt.mdifferentiableAt (by simp))
      (eiAt.mdifferentiableAt (by simp))]
    exact orth _ _
  have gdet := rest_mass_actual_native_chart_det_positive_of_same_spacelike_graph κ B e y yt smooth ec ei sym pos
  have derivative : fderiv ℝ (j∘e.symm) y=
      (chartForward p (v y)).comp (mfderiv NativeSpaceModel STModel v y) := by
    change fderiv ℝ (χ∘v) y=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp y (χC.mdifferentiableAt (by simp))
      (vC.mdifferentiableAt (by simp))]
    rfl
  have gram : actualGraphImmersionNativeH G (j∘e.symm) y=restMassActualNativeSpatialSectionPull v B y := by
    ext i k
    change chartB G (χ (v y)) (fderiv ℝ (j∘e.symm) y (endUnitAxis i))
      (fderiv ℝ (j∘e.symm) y (endUnitAxis k))=_
    rw [derivative]
    let L := mfderiv NativeSpaceModel STModel v y
    change chartB (coordTensor B p) (χ (v y)) (chartForward p (v y) (L (endUnitAxis i)))
       (chartForward p (v y) (L (endUnitAxis k)))=B (v y) (L (endUnitAxis i)) (L (endUnitAxis k))
    rw [chartB_read_right,chartBackward_forward] <;> exact χsrc
  have f1 : ContDiffAt ℝ 1 F x := fC.of_le (by simp)
  have nf : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ F z :=
    (f1.eventually (by simp)).mono (fun _ c=>c.differentiableAt (by decide))
  have jc : ContDiffAt ℝ ∞ (j∘e.symm) (F x) := fx.symm ▸ jC
  have j1 : ContDiffAt ℝ 1 (j∘e.symm) (F x) := jc.of_le (by simp)
  have nj : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ (j∘e.symm) (F z) :=
    (fC.continuousAt.eventually (j1.eventually (by simp))).mono
      (fun _ c=>c.differentiableAt (by decide))
  have native := actualGraph_same_true_maximal_condition_under_spatial_rechart G (j∘e.symm) (n∘e.symm) F x
    (by rw [fx];change MetricConnectionAt G (χ (v y));rwa [vp])
    (jc.of_le (by simp)) (fC.of_le (by simp)) (nf.and nj)
    (by rw [fx];exact right) (by rw [fx,gram];exact gdet.ne') nondeg
  exact (actual_native_maximal_gauge_reads_only_the_germ_of_the_true_immersion_and_its_normal_value G
    (same j).symm (same n).eq_of_nhds.symm).trans (native.trans (congrArg
      (actualGraphImmersionMaximalGauge G (j∘e.symm) (n∘e.symm)) fx))

#print axioms kn_actual_the_original_spacelike_section_and_its_own_normal_keep_their_true_maximal_gauge_in_two_arbitrary_genuine_smooth_orbit_charts_at_the_same_original_event
end
end EMClassification.Tod3.Recovery
