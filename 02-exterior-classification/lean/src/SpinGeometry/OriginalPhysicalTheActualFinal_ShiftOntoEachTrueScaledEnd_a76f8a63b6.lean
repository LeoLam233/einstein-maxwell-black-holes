import TOD2_FORWARD_KN_ACTUAL_THE_RESTRICTION_OF_AN_ACTUAL_SPACETIME_COVECTOR_TO_EACH_REAL_SECTION_HAS_THE_ORDINARY_COVECTOR_TRANSITION_IN_EVERY_PAIR_OF_NATIVE_REGULAR_CHARTS_M97
import integration_tod3.SpinActualSpatialAtlasScalar

/-! Write one fixed physical section in a true scaled end chart and
in an ordinary Gauss chart. The written quantities are restrictions
of the same spacetime tensors. In particular the same three columns
give h, Maxwell, curvature and the covector whose double raise gives Z. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford RestHarmonic Recovery
open StationaryRicci ChartCovariance SpatialChartCovariance
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7800000

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
  {A : ActualSpatialMetricAtlas Q} {D : Set M}

theorem one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
    (P : RestActualNativeSection A D)
    (e : OpenPartialHomeomorph Q SpaceModel) (p x : Q)
    (xe : x∈e.source) (xp : x∈(A.chart p).source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (pF : ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source) :
    let F := A.chart p ∘ e.symm
    let J := actualSpatialTransferMatrix (fderiv ℝ F (e x))
    ContDiffAt ℝ ∞ F (e x) ∧
    (∀B : MetricField M,restMassActualNativeSpatialSectionPull (P.lift ∘ e.symm) B (e x)=
      J.transpose*P.nativeForm B p (A.chart p x)*J) ∧
    ∀ b : (m:M)→TVec m→L[ℝ]ℝ,
      (fun i:Ix3=>b ((P.lift ∘ e.symm) (e x))
        (mfderiv NativeSpaceModel STModel (P.lift ∘ e.symm) (e x) (endUnitAxis i)))=
      J.transpose.mulVec (knActualNativeSectionOneForm P b p (A.chart p x)) := by
  intro F J
  let c := A.chart p
  let u := e x
  let v := c x
  let s := P.lift ∘ e.symm
  let t := P.lift ∘ c.symm
  let a := P.lift x
  let l := fderiv ℝ F u
  have ue : u∈e.target := e.map_source xe
  have vc : v∈c.target := c.map_source xp
  have su : s u=a := congrArg P.lift (e.left_inv xe)
  have tv : t v=a := congrArg P.lift (c.left_inv xp)
  have eq : F u=v := congrArg (c:Q→SpaceModel) (e.left_inv xe)
  have cc : ContMDiffAt CutModel NativeSpaceModel ∞ c (e.symm u) := by
    rw [e.left_inv xe]
    exact pF.contMDiffAt (c.open_source.mem_nhds xp)
  have fs := cc.comp u (eI.contMDiffAt (e.open_target.mem_nhds ue))
  have fm : ContDiffAt ℝ ∞ F u := contMDiffAt_iff_contDiffAt.mp fs
  have fD : DifferentiableAt ℝ F u := fm.differentiableAt (by simp)
  have tC := (P.written p v vc).contMDiffAt (c.open_target.mem_nhds vc)
  have near : ∀ᶠ y in 𝓝 u,e.symm y∈c.source := by
    have K := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ue)).tendsto
    rw [e.left_inv xe] at K
    exact K.eventually (c.open_source.mem_nhds xp)
  have germ : s=ᶠ[𝓝 u]t ∘ F := near.mono (fun y hy=>by
    change P.lift (e.symm y)=P.lift (c.symm (c (e.symm y)))
    rw [c.left_inv hy])
  have tf : ContMDiffAt NativeSpaceModel STModel ∞ t (F u) := eq.symm ▸ tC
  have sC : ContMDiffAt NativeSpaceModel STModel ∞ s u := (tf.comp u fs).congr_of_eventuallyEq germ
  have axis (i : Ix3) : l (endUnitAxis i)=∑j : Ix3,J j i • endUnitAxis j := by
    change l (endUnitAxis i)=∑ j : Ix3,actualSpatialTransferMatrix l j i • endUnitAxis j
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (l (endUnitAxis i))).symm
  refine ⟨fm,?_,?_⟩
  · intro B
    let C := extChartAt STModel a
    let d := C ∘ s
    let g := C ∘ t
    let T := coordTensor B a
    have ys : s u∈C.source := su.symm ▸ mem_extChartAt_source a
    have zt : t v∈C.source := tv.symm ▸ mem_extChartAt_source a
    have CS : ContMDiffOn STModel NativeSpaceTimeModel ∞ C C.source := by
      simpa only [C,extChartAt_source] using
        (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
          (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
    have Cd := CS.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds ys)
    have Cg := CS.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds zt)
    have dD : DifferentiableAt ℝ d u := (contMDiffAt_iff_contDiffAt.mp (Cd.comp u sC)).differentiableAt (by simp)
    have gD : DifferentiableAt ℝ g v := (contMDiffAt_iff_contDiffAt.mp (Cg.comp v tC)).differentiableAt (by simp)
    have dg : d=ᶠ[𝓝 u]g ∘ F := germ.mono (fun y hy=>congrArg C hy)
    have pv : d u=g v := by unfold d g;rw [Function.comp_apply,Function.comp_apply,su,tv]
    have dg' : HasFDerivAt g (fderiv ℝ g v) (F u) := eq.symm ▸ gD.hasFDerivAt
    have cols : fderiv ℝ d u=(fderiv ℝ g v).comp l :=
      ((dg'.comp u fD.hasFDerivAt).congr_of_eventuallyEq dg).fderiv
    have target : P.nativeForm B p v=restMassActualSpatialPullTwo g T v := by
      ext i j
      exact rest_mass_actual_native_section_reads_in_any_ambient_chart t B v a tC zt i j
    change restMassActualNativeSpatialSectionPull s B u=J.transpose*P.nativeForm B p v*J
    rw [target]
    ext i j
    rw [rest_mass_actual_native_section_reads_in_any_ambient_chart s B u a sC ys i j]
    rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian d T u dD i j,pv,cols]
    simp only [ContinuousLinearMap.comp_apply,axis]
    exact rest_mass_actual_spatial_form_expand_matrix g T v gD J i j
  · intro b
    have castRead (m n : M) (h : m=n) (v : TVec m) :
        b n (tangentSpaceCast STModel m n v)=b m v := by subst n;rfl
    have scalar (i : Ix3) :
        b (s u) (mfderiv NativeSpaceModel STModel s u (endUnitAxis i)) =
          b (t v) (mfderiv NativeSpaceModel STModel t v (l (endUnitAxis i))) := by
      calc
        _=b ((t∘F) u) (mfderiv NativeSpaceModel STModel (t∘F) u (endUnitAxis i)) := by
          rw [germ.mfderiv_eq (I:=NativeSpaceModel) (I':=STModel)]
          exact castRead ((t∘F) u) (s u) germ.self_of_nhds.symm _
        _=b (t (F u)) (mfderiv NativeSpaceModel STModel t (F u) (l (endUnitAxis i))) := by
          rw [mfderiv_comp u (tf.mdifferentiableAt (by simp)) fD.mdifferentiableAt,mfderiv_eq_fderiv]
          rfl
        _=_ := by rw [eq]
    funext i
    change b (s u) (mfderiv NativeSpaceModel STModel s u (endUnitAxis i)) =
      ∑ j : Ix3,J j i*b (t v) (mfderiv NativeSpaceModel STModel t v (endUnitAxis j))
    rw [scalar]
    let w : SpaceModel→L[ℝ]ℝ := (b (t v)).comp (mfderiv NativeSpaceModel STModel t v)
    change w (l (endUnitAxis i)) = ∑ j : Ix3,J j i*w (endUnitAxis j)
    rw [axis,map_sum]
    simp only [map_smul,smul_eq_mul]

/-- The scalar curvature needed in the Gauss book is exactly the
original scalar computed from the rescaled induced metric, with its own
ambient profile and height; the larger chart need not be in the atlas. -/
theorem the_actual_scaled_induced_metric_has_the_same_full_Gauss_scalar_as_its_original_native_chart
    (P : RestActualNativeSection A D) (g : MetricField M)
    (e : OpenPartialHomeomorph Q SpaceModel) (p x : Q)
    (xe : x∈e.source) (xp : x∈(A.chart p).source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (pF : ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (gram : ∀y∈(A.chart p).target,A.metric p y=P.nativeForm g p y)
    (sym : ∀y∈(A.chart p).target,(A.metric p y).transpose=A.metric p y)
    (pos : ∀y∈(A.chart p).target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (hpos : ∀y∈e.target∩e.symm ⁻¹' (A.chart p).source,
      0<(restMassActualNativeSpatialSectionPull (P.lift ∘ e.symm) g y).det) :
    actualNativeFullScalarCurvature (restMassActualNativeSpatialSectionPull (P.lift ∘ e.symm) g) (e x)=
      actualNativeFullScalarCurvature (A.metric p) (A.chart p x) := by
  let c := A.chart p
  let y := e x
  let F := c ∘ e.symm
  let H := restMassActualNativeSpatialSectionPull (P.lift ∘ e.symm) g
  let U : Set SpaceModel := e.target∩e.symm ⁻¹' c.source
  have OU : IsOpen U := e.symm.continuousOn.isOpen_inter_preimage e.open_target c.open_source
  have yU : y∈U := by
    refine ⟨e.map_source xe,?_⟩
    change e.symm (e x)∈c.source
    rwa [e.left_inv xe]
  have Fy : F y=c x := congrArg (c:Q→SpaceModel) (e.left_inv xe)
  have Fmap : MapsTo F U c.target := fun u h=>c.map_source h.2
  have Fsmooth : ContDiffOn ℝ ∞ F U := contMDiffOn_iff_contDiffOn.mp
    (pF.comp (eI.mono inter_subset_left) (fun _ hu=>hu.2))
  have pull (u : SpaceModel) (hu : u∈U) : H u=actualCoordinatePull F (A.metric p) u := by
    let w := e.symm u
    have writer : e w=u := e.right_inv hu.1
    have report := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
      P e p w (e.map_target hu.1) hu.2 eI pF
    have cov := report.2.1 g
    change H (e w)= (actualSpatialTransferMatrix (fderiv ℝ F (e w))).transpose*
      P.nativeForm g p (c w)*actualSpatialTransferMatrix (fderiv ℝ F (e w)) at cov
    rw [writer,←gram (c w) (c.map_source hu.2)] at cov
    have df : DifferentiableAt ℝ F u :=
      ((Fsmooth u hu).contDiffAt (OU.mem_nhds hu)).differentiableAt (by simp)
    have J := actual_spatial_written_Jacobian_matches_native F u df
    change H u=(actualChartJacobian F u).transpose*A.metric p (F u)*actualChartJacobian F u
    rw [J]
    exact cov
  have Jinv (u : SpaceModel) (hu : u∈U) : IsUnit (actualChartJacobian F u).det := by
    refine isUnit_iff_ne_zero.mpr (fun n=>?_ )
    have Dg := congrArg Matrix.det (pull u hu)
    change (H u).det=((actualChartJacobian F u).transpose*A.metric p (F u)*actualChartJacobian F u).det at Dg
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,n,zero_mul,zero_mul] at Dg
    exact (hpos u hu).ne' Dg
  have same : H=ᶠ[𝓝 y]actualCoordinatePull F (A.metric p) := (OU.eventually_mem yU).mono pull
  change actualNativeFullScalarCurvature H y=_
  rw [actual_native_scalar_curvature_on_same_germ same]
  have G := (actual_spatial_ricci_and_scalar_pull (A.metric p) F U c.target OU c.open_target
    Fsmooth Fmap Jinv (A.metricSmooth p) sym pos y yU).2
  rwa [Fy] at G

#print axioms the_actual_scaled_induced_metric_has_the_same_full_Gauss_scalar_as_its_original_native_chart
#print axioms one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
end
end EMClassification.Tod3.C30RSeatFlux
