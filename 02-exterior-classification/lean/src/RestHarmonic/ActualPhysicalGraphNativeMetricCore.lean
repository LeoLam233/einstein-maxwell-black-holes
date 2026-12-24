import integration_tod3.RestActualNativeSpatialSectionAtlas

/-! The spatial metric/one-form pullback of the same actual section
needs no supplied metric-chart covariance. We derive the transition
law from equality of the two physical section germs, and smoothness
from the actual ambient coefficient functions. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

theorem rest_mass_actual_native_section_pull_smooth_of_actual_tensor
    (s : SpaceModel→M) (B : MetricField M) (BC : SmoothTwoTensor B)
    (U : Set SpaceModel) (Uo : IsOpen U) (sC : ContMDiffOn NativeSpaceModel STModel ∞ s U)
    (i j : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>restMassActualNativeSpatialSectionPull s B y i j) U := by
  intro x hx
  let a := s x
  let e := extChartAt STModel a
  let V := U∩s ⁻¹' e.source
  have xV : x∈V := ⟨hx,mem_extChartAt_source a⟩
  have Vo : IsOpen V := sC.continuousOn.isOpen_inter_preimage Uo (isOpen_extChartAt_source a)
  let f := e ∘ s
  have fC : ContDiffOn ℝ ∞ f V :=
    rest_mass_actual_native_section_true_written_Cinfty s U a sC
  have Bc : ∀ i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B a z i j) e.target :=
    actualWrittenMetric_coefficient_contDiffOn B BC a
  have W := rest_mass_actual_native_spatial_pull_smooth_plain f (coordTensor B a) V e.target
    Vo fC (fun y hy=>e.map_source hy.2) Bc i j
  have E : (fun y=>restMassActualNativeSpatialSectionPull s B y i j)=ᶠ[𝓝 x]
      (fun y=>restMassActualSpatialPullTwo f (coordTensor B a) y i j) := by
    filter_upwards [Vo.eventually_mem xV] with y hy
    exact rest_mass_actual_native_section_reads_in_any_ambient_chart s B y a
      ((sC y hy.1).contMDiffAt (Uo.mem_nhds hy.1)) hy.2 i j
  exact ((W x xV).contDiffAt (Vo.mem_nhds xV)).congr_of_eventuallyEq E |>.contDiffWithinAt

theorem rest_mass_actual_native_section_metric_overlap_from_actual_maps
    (s : Y→M) (B : MetricField M) (p q : OpenPartialHomeomorph Y SpaceModel) (x : Y)
    (hx : x∈p.source∩q.source)
    (Sp : ContMDiffAt NativeSpaceModel STModel ∞ (s ∘ p.symm) (p x))
    (Sq : ContMDiffAt NativeSpaceModel STModel ∞ (s ∘ q.symm) (q x))
    (Tr : DifferentiableAt ℝ (q ∘ p.symm) (p x)) :
    restMassActualNativeSpatialSectionPull (s ∘ p.symm) B (p x)=
      actualNativeSpatialMetricPull (restMassActualNativeSpatialSectionPull (s ∘ q.symm) B)
        (q ∘ p.symm) (p x) := by
  let y := p x
  let z := q x
  let sₚ := s ∘ p.symm
  let s_q := s ∘ q.symm
  let a := s x
  let e := extChartAt STModel a
  let f := e ∘ sₚ
  let g := e ∘ s_q
  let F := coordTensor B a
  let T := q ∘ p.symm
  let L := fderiv ℝ T y
  let J := actualSpatialJacobian T y
  have hy : y∈p.target := p.map_source hx.1
  have hz : z∈q.target := q.map_source hx.2
  have sy : sₚ y=a := congrArg s (p.left_inv hx.1)
  have tz : s_q z=a := congrArg s (q.left_inv hx.2)
  have ys : sₚ y∈e.source := sy.symm ▸ mem_extChartAt_source a
  have zt : s_q z∈e.source := tz.symm ▸ mem_extChartAt_source a
  have en : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have eC : ContMDiffAt STModel NativeSpaceTimeModel ∞ e a :=
    en.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have fD : DifferentiableAt ℝ f y := by
    have ec : ContMDiffAt STModel NativeSpaceTimeModel ∞ e (sₚ y) := sy.symm ▸ eC
    exact (contMDiffAt_iff_contDiffAt.mp (ec.comp y Sp)).differentiableAt (by simp)
  have gD : DifferentiableAt ℝ g z := by
    have ec : ContMDiffAt STModel NativeSpaceTimeModel ∞ e (s_q z) := tz.symm ▸ eC
    exact (contMDiffAt_iff_contDiffAt.mp (ec.comp z Sq)).differentiableAt (by simp)
  have R : f=ᶠ[𝓝 y](g ∘ T) := by
    let O := p.target∩p.symm ⁻¹' q.source
    have op : IsOpen O := p.symm.continuousOn.isOpen_inter_preimage p.open_target q.open_source
    have yy : y∈O := by
      refine ⟨hy,?_⟩
      change p.symm (p x)∈q.source
      rw [p.left_inv hx.1]
      exact hx.2
    filter_upwards [op.eventually_mem yy] with v hv
    change e (s (p.symm v))=e (s (q.symm (q (p.symm v))))
    rw [q.left_inv hv.2]
  have Tz : T y=z := congrArg q (p.left_inv hx.1)
  have fz : f y=g z := by unfold f g; rw [Function.comp_apply,Function.comp_apply,sy,tz]
  have dg : HasFDerivAt g (fderiv ℝ g z) (T y) := Tz.symm ▸ gD.hasFDerivAt
  have Jf : fderiv ℝ f y=(fderiv ℝ g z).comp L :=
    ((dg.comp y Tr.hasFDerivAt).congr_of_eventuallyEq R).fderiv
  have Jv (i : Ix3) : L (endUnitAxis i)=∑ a : Ix3,J a i • endUnitAxis a := by
    change L (endUnitAxis i)=∑ a : Ix3,actualSpatialTransferMatrix L a i • endUnitAxis a
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (L (endUnitAxis i))).symm
  have E : restMassActualNativeSpatialSectionPull s_q B z=restMassActualSpatialPullTwo g F z := by
    ext i j
    exact rest_mass_actual_native_section_reads_in_any_ambient_chart s_q B z a Sq zt i j
  unfold actualNativeSpatialMetricPull
  change restMassActualNativeSpatialSectionPull sₚ B y=J.transpose*restMassActualNativeSpatialSectionPull s_q B (T y)*J
  rw [Tz,E]
  ext i j
  rw [show restMassActualNativeSpatialSectionPull sₚ B y i j=restMassActualSpatialPullTwo f F y i j from
    rest_mass_actual_native_section_reads_in_any_ambient_chart sₚ B y a Sp ys i j]
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian f F y fD i j,fz,Jf]
  simp only [ContinuousLinearMap.comp_apply,Jv]
  exact rest_mass_actual_spatial_form_expand_matrix g F z gD J i j

#print axioms rest_mass_actual_native_section_pull_smooth_of_actual_tensor
#print axioms rest_mass_actual_native_section_metric_overlap_from_actual_maps
end
end EMClassification.Tod3.RestHarmonic
