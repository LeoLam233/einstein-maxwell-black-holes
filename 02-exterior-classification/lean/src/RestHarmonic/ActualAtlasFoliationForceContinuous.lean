import integration_tod3.RestActualAtlasFoliationJacobi

/-! A genuine original atlas lapse force is automatically
continuous and uses the same symmetric induced metric. The
continuity is read from the original coordinate divergence with
the true positive lapse and volume denominator. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem RestMassActualAtlasFoliationChart.actual_induced_metric_symmetric
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p) (x : SpaceModel) (hx : x∈(A.chart p).target) :
    (A.metric p x).transpose=A.metric p x := by
  rw [C.hReads hx]
  ext i j
  exact congrArg (fun A' : Matrix Ix4 Ix4 ℝ=>A' i.succ j.succ)
    (C.W.sym (restTimeWrittenSlice C.τ x))

theorem rest_mass_actual_original_atlas_lapse_force_continuous
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (B : ∀ p,RestMassActualAtlasFoliationChart A N Q p) (hDim : Module.finrank ℝ SpaceTimeModel=4) :
    Continuous Q := by
  have ⟨Ns,Np,_,PDE⟩ :=
    rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q B hDim
  have sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y :=
    fun p y hy=>(B p).actual_induced_metric_symmetric y hy
  have Qs (p : Y) : ContinuousOn (Q ∘ (A.chart p).symm) (A.chart p).target := by
    let e := A.chart p
    let O := e.target
    let u := N ∘ e.symm
    let h := A.metric p
    let ρ := actualHorizontalChartDensity h
    let Z := restMassNativeGradient h u
    let D := fun y=>∑ i : Ix3,normCutSpatialPartial (fun z=>ρ z*Z z i) y i
    have UD := (Ns p).fderiv_of_isOpen e.open_target (by simp : ∞+1≤∞)
    have ρC : ContDiffOn ℝ ∞ ρ O := by
      unfold ρ actualHorizontalChartDensity
      exact (actualMatrix_det_contDiffOn O h (A.metricSmooth p)).sqrt
        (fun y hy=>(A.metricPositive p y hy).ne')
    have iu (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>(h y)⁻¹ i j) O :=
      actualMatrix_inverse_coefficient_contDiffOn O h (A.metricSmooth p)
        (fun y hy=>(A.metricPositive p y hy).ne') i j
    have ZC (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Z y i) O := by
      unfold Z restMassNativeGradient
      exact ContDiffOn.sum (fun j _=>(iu i j).mul (UD.clm_apply contDiffOn_const))
    have DC : ContDiffOn ℝ ∞ D O := by
      unfold D normCutSpatialPartial
      exact ContDiffOn.sum (fun i _=>((ρC.mul (ZC i)).fderiv_of_isOpen e.open_target
        (by simp : ∞+1≤∞)).clm_apply contDiffOn_const)
    have F : ContDiffOn ℝ ∞ (fun y=>D y/(ρ y*u y)) O :=
      DC.div (ρC.mul (Ns p)) (fun y hy=>mul_ne_zero
        (Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne' (Np (e.symm y)).ne')
    apply F.continuousOn.congr
    intro y hy
    have H (i j : Ix3) : DifferentiableAt ℝ (fun z=>h z i j) y :=
      (((A.metricSmooth p i j) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have ZD (i : Ix3) : DifferentiableAt ℝ (fun z=>Z z i) y :=
      (((ZC i) y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have T := actualHorizontal_density_divergence_true h Z y (A.metricPositive p y hy)
      H ((e.open_target.eventually_mem hy).mono (fun z hz=>sym p z hz)) ZD
    simp only [actualHorizontal_axes_same_as_intrinsic] at T
    change D y=ρ y*restMassNativeLapseLaplacian h u y at T
    change Q (e.symm y)=D y/(ρ y*u y)
    rw [T,PDE p y hy]
    apply (eq_div_iff (mul_ne_zero
      (Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne' (Np (e.symm y)).ne')).2
    change Q (e.symm y)*(ρ y*u y)=ρ y*(Q (e.symm y)*u y)
    ring
  rw [continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  have S := A.memSource x
  have D := ((Qs x) (e x) (e.map_source S)).continuousAt (e.open_target.mem_nhds (e.map_source S))
  have F := D.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds S))
  apply F.congr
  filter_upwards [e.open_source.mem_nhds S] with y hy
  change Q (e.symm (e y))=Q y
  rw [e.left_inv hy]

#print axioms RestMassActualAtlasFoliationChart.actual_induced_metric_symmetric
#print axioms rest_mass_actual_original_atlas_lapse_force_continuous
end
end EMClassification.Tod3.RestHarmonic
