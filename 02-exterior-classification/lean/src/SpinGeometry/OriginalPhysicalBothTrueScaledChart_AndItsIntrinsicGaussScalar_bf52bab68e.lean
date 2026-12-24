
import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionRechartsItsSameMetricBothTwoFormsAndKillingShiftOntoEachTrueScaledEnd

/-! The rescaled metric is not an independent positive metric. Its exact
determinant is the true positive Gauss determinant times the square of an
actually invertible chart differential. This removes the separate scaled
determinant hypothesis from the physical scalar and current prices. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford RestHarmonic Recovery
open StationaryRicci ChartCovariance SpatialChartCovariance
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
  {A : ActualSpatialMetricAtlas Q} {D : Set M}

private theorem an_actual_pair_of_smooth_spatial_chart_inverses_has_nonzero_true_transition_determinant
    (c e : OpenPartialHomeomorph Q SpaceModel) (z : SpaceModel)
    (ze : z∈e.target) (zc : e.symm z∈c.source)
    (cf : ContMDiffOn CutModel NativeSpaceModel ∞ c c.source)
    (ci : ContMDiffOn NativeSpaceModel CutModel ∞ c.symm c.target)
    (ef : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (ei : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target) :
    (actualSpatialTransferMatrix (fderiv ℝ (c ∘ e.symm) z)).det≠0 := by
  let F : SpaceModel→SpaceModel := c ∘ e.symm
  let R : SpaceModel→SpaceModel := e ∘ c.symm
  let x := e.symm z
  let y := F z
  have cy : y∈c.target := c.map_source zc
  have cx : c.symm y=x := c.left_inv zc
  have ex : x∈e.source := e.map_target ze
  have D : DifferentiableAt ℝ F z := by
    have cfd := cf.contMDiffAt (c.open_source.mem_nhds zc)
    have eid := ei.contMDiffAt (e.open_target.mem_nhds ze)
    exact (contMDiffAt_iff_contDiffAt.mp (cfd.comp z eid)).differentiableAt (by simp)
  have E : DifferentiableAt ℝ R y := by
    have cid := ci.contMDiffAt (c.open_target.mem_nhds cy)
    have efd : ContMDiffAt CutModel NativeSpaceModel ∞ e (c.symm y) := by
      rw [cx]; exact ef.contMDiffAt (e.open_source.mem_nhds ex)
    exact (contMDiffAt_iff_contDiffAt.mp (efd.comp y cid)).differentiableAt (by simp)
  have O : IsOpen (e.target∩e.symm ⁻¹' c.source) :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target c.open_source
  have germ : R ∘ F=ᶠ[𝓝 z](id:SpaceModel→SpaceModel) := by
    filter_upwards [O.eventually_mem ⟨ze,zc⟩] with w hw
    change e (c.symm (c (e.symm w)))=w
    rw [c.left_inv hw.2,e.right_inv hw.1]
  have chain : (fderiv ℝ R y).comp (fderiv ℝ F z)=ContinuousLinearMap.id ℝ SpaceModel :=
    (E.hasFDerivAt.comp z D.hasFDerivAt).fderiv.symm.trans
      (germ.fderiv_eq.trans (hasFDerivAt_id z).fderiv)
  have I₃ : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
    change LinearMap.toMatrix _ _ (LinearMap.id : SpaceModel→ₗ[ℝ]SpaceModel)=1
    exact LinearMap.toMatrix_id _
  have mul : actualSpatialTransferMatrix (fderiv ℝ R y)*actualSpatialTransferMatrix (fderiv ℝ F z)=1 := by
    rw [←actual_spatial_transfer_comp,chain,I₃]
  have det := congrArg Matrix.det mul
  rw [Matrix.det_mul,Matrix.det_one] at det
  intro zero
  rw [zero,mul_zero] at det
  exact zero_ne_one det

theorem the_actual_scaled_section_det_and_scalar_come_from_its_same_original_positive_Gauss_metric_without_an_independent_scaled_positivity_price
    (P : RestActualNativeSection A D) (g : MetricField M) (e : OpenPartialHomeomorph Q SpaceModel)
    (p : Q)
    (ef : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (ei : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (pf : ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (pi : ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (gram : ∀z∈(A.chart p).target,A.metric p z=P.nativeForm g p z)
    (sym : ∀z∈(A.chart p).target,(A.metric p z).transpose=A.metric p z)
    (pos : ∀z∈(A.chart p).target,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v) :
    let H := restMassActualNativeSpatialSectionPull (P.lift ∘ e.symm) g
    let c := A.chart p
    (∀z∈e.target∩e.symm ⁻¹' c.source,
      let J := actualSpatialTransferMatrix (fderiv ℝ (c ∘ e.symm) z)
      (H z).det=J.det^2*(A.metric p (c (e.symm z))).det ∧ 0<(H z).det) ∧
    ∀q∈e.source∩c.source,actualNativeFullScalarCurvature H (e q)=
      actualNativeFullScalarCurvature (A.metric p) (c q) := by
  intro H c
  have det (z : SpaceModel) (hz : z∈e.target∩e.symm ⁻¹' c.source) :
      let J := actualSpatialTransferMatrix (fderiv ℝ (c ∘ e.symm) z)
      (H z).det=J.det^2*(A.metric p (c (e.symm z))).det ∧ 0<(H z).det := by
    intro J
    let q := e.symm z
    have qr : e q=z := e.right_inv hz.1
    have qe : q∈e.source := e.map_target hz.1
    have qc : q∈c.source := hz.2
    have Jn : J.det≠0 :=
      an_actual_pair_of_smooth_spatial_chart_inverses_has_nonzero_true_transition_determinant
        c e z hz.1 hz.2 pf pi ef ei
    have Hm := (one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
      P e p q qe qc ei pf).2.1 g
    change H (e q)= (actualSpatialTransferMatrix (fderiv ℝ (c ∘ e.symm) (e q))).transpose*
      P.nativeForm g p (c q)*actualSpatialTransferMatrix (fderiv ℝ (c ∘ e.symm) (e q)) at Hm
    rw [qr,←gram (c q) (c.map_source qc)] at Hm
    change H z=J.transpose*A.metric p (c q)*J at Hm
    have Mpos : 0<(A.metric p (c q)).det := A.metricPositive p _ (c.map_source qc)
    have exactDet : (H z).det=J.det^2*(A.metric p (c q)).det := by
      rw [Hm,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
      ring
    refine ⟨exactDet,?_⟩
    rw [exactDet]
    exact mul_pos (sq_pos_of_ne_zero Jn) Mpos
  exact ⟨det,fun q hq=>
    the_actual_scaled_induced_metric_has_the_same_full_Gauss_scalar_as_its_original_native_chart
      P g e p q hq.1 hq.2 ei pf gram sym pos (fun z hz=>(det z hz).2)⟩
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_actual_scaled_section_det_and_scalar_come_from_its_same_original_positive_Gauss_metric_without_an_independent_scaled_positivity_price
