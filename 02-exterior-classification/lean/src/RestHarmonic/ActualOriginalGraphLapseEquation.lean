import integration_tod3.RestActualFoliationIntrinsicAcceleration

/-! The original maximal-lapse equation is read directly in its
true adapted foliation. Both derivatives are evaluated on one
physical metric. The normal acceleration is tangential, and its
spacetime volume density cancels the factor 1/N, leaving exactly
the induced spatial divergence of the true gradient. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem RestActualOriginalMaximalFoliation.spatialMetric_positive_det
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈U) :
    0<(W.spatialMetric τ x).det := by
  let z := restTimeWrittenSlice τ x
  have E := rest_mass_true_foliation_spacetime_volume_is_lapse_times_spatial W.metric W.normal W.lapse z
    (W.connection z hx) (W.neg z hx) (W.lapsePos z hx) (W.unit z hx) (W.lower z hx)
  have P : 0<chartVolumeDensity W.metric z := by
    unfold chartVolumeDensity
    exact Real.sqrt_pos_of_pos (abs_pos.mpr (W.neg z hx).ne)
  rw [E] at P
  by_contra! h
  change (restMassPhysicalSpatialBlock W.metric z).det≤0 at h
  change 0<W.lapse z*Real.sqrt (restMassPhysicalSpatialBlock W.metric z).det at P
  rw [Real.sqrt_eq_zero_of_nonpos h,mul_zero] at P
  exact (lt_irrefl _ P)

theorem RestActualOriginalMaximalFoliation.spatial_written_smooth
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ) :
    let V := (restTimeWrittenSlice τ) ⁻¹' U
    ContDiffOn ℝ ∞ (W.spatialLapse τ) V ∧
      ∀ i j : Ix3,ContDiffOn ℝ ∞ (fun x=>W.spatialMetric τ x i j) V := by
  let V := (restTimeWrittenSlice τ) ⁻¹' U
  have J : ContDiff ℝ ∞ (restTimeWrittenSlice τ) := contDiff_const.add restSpatialToSpaceTime.contDiff
  have T : MapsTo (restTimeWrittenSlice τ) V U := fun _ h=>h
  refine ⟨W.lapseC.comp J.contDiffOn T,?_⟩
  intro i j
  change ContDiffOn ℝ ∞ ((fun z=>W.metric z i.succ j.succ) ∘ restTimeWrittenSlice τ) V
  exact (W.metricC i.succ j.succ).comp J.contDiffOn T

theorem RestActualOriginalMaximalFoliation.spacetime_acceleration_divergence_reads_lapse
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈U) :
    let h := W.spatialMetric τ
    let N := W.spatialLapse τ
    let z := restTimeWrittenSlice τ x
    N x*chartVectorDivergence W.metric W.acceleration z=restMassNativeLapseLaplacian h N x := by
  let z := restTimeWrittenSlice τ x
  let h := W.spatialMetric τ
  let N := W.spatialLapse τ
  let ρ := actualHorizontalChartDensity h
  let a := W.acceleration
  let G := W.metric
  let D := chartVolumeDensity G
  let V := (restTimeWrittenSlice τ) ⁻¹' U
  have O : IsOpen V := W.O.preimage (rest_true_time_slice_continuous τ)
  have Z := W.connection z hx
  have zG : MetricJetAt G z := fun i j=>
    (((W.metricC i j) z hx).contDiffAt (W.O.mem_nhds hx)).differentiableAt (by simp)
  have zNear : ∀ᶠ y in 𝓝 z,MetricConnectionAt G y :=
    (W.O.eventually_mem hx).mono (fun y hy=>W.connection y hy)
  have n2 := ((W.normalC z hx).contDiffAt (W.O.mem_nhds hx)).of_le
    (show (1+1:WithTop ENat)≤∞ by simp)
  have A := chartCovariantVectorSlot_differentiable G W.normal z Z zNear n2
  have aD : DifferentiableAt ℝ a z := A.clm_apply (n2.differentiableAt (by norm_num))
  have jD (i : Ix4) : DifferentiableAt ℝ (fun y=>a y i) z :=
    (axisRead i).differentiableAt.comp z aD
  have Dj (i : Ix4) : DifferentiableAt ℝ (fun y=>D y*a y i) z :=
    (chartVolume_differentiable G z zG (W.neg z hx)).mul (jD i)
  have f0 : (fun y=>D y*a y 0)=ᶠ[𝓝 z](fun _=>(0:ℝ)) :=
    (W.O.eventually_mem hx).mono (fun y hy=>by
      change D y*W.acceleration y 0=0
      rw [(W.acceleration_and_symmetry y hy).1,mul_zero])
  have p0 : chartPartial (fun y=>D y*a y 0) z 0=0 := by
    unfold chartPartial
    rw [f0.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) z).fderiv,_root_.zero_apply]
  have dS (i : Ix3) : chartPartial (fun y=>D y*a y i.succ) z i.succ=
      normCutSpatialPartial (fun y=>ρ y*restMassNativeGradient h N y i) x i := by
    have E : (fun y=>D (restTimeWrittenSlice τ y)*a (restTimeWrittenSlice τ y) i.succ)=ᶠ[𝓝 x]
        (fun y=>ρ y*restMassNativeGradient h N y i) := by
      filter_upwards [(show ∀ᶠ y in 𝓝 x,y∈V from O.mem_nhds hx)] with y hy
      have v := rest_mass_true_foliation_spacetime_volume_is_lapse_times_spatial G W.normal W.lapse
        (restTimeWrittenSlice τ y) (W.connection _ hy) (W.neg _ hy) (W.lapsePos _ hy) (W.unit _ hy) (W.lower _ hy)
      change D (restTimeWrittenSlice τ y)=N y*ρ y at v
      rw [v,W.spatial_acceleration_true_gradient τ y hy (W.spatialMetric_positive_det τ y hy).ne' i]
      change N y*ρ y*(restMassNativeGradient h N y i/N y)=_
      have N0 : N y≠0 := (W.lapsePos _ hy).ne'
      calc
        _=(N y/N y)*(ρ y*restMassNativeGradient h N y i) := by ring
        _=_ := by rw [div_self N0,one_mul]
    rw [←rest_actual_on_same_slice_spatial_derivative _ τ x (Dj i.succ) i]
    unfold graphDir normCutSpatialPartial
    rw [E.fderiv_eq]
  have gPos := W.spatialMetric_positive_det τ x hx
  obtain ⟨nS,hS⟩ := W.spatial_written_smooth τ
  have hD (i j : Ix3) : DifferentiableAt ℝ (fun y=>h y i j) x :=
    (((hS i j) x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have hSym : ∀ᶠ y in 𝓝 x,(h y).transpose=h y := Eventually.of_forall (fun y=>by
    ext i j
    exact congrArg (fun G : Matrix Ix4 Ix4 ℝ=>G i.succ j.succ) (W.sym (restTimeWrittenSlice τ y)))
  have dN : ContDiffOn ℝ ∞ (fderiv ℝ N) V := nS.fderiv_of_isOpen O (by simp)
  have dG (i : Ix3) : DifferentiableAt ℝ (fun y=>restMassNativeGradient h N y i) x := by
    have E : ContDiffOn ℝ ∞ (fun y=>restMassNativeGradient h N y i) V := by
      unfold restMassNativeGradient
      exact ContDiffOn.sum (fun j _=>((actualMatrix_inverse_coefficient_contDiffOn V h hS
        (fun y hy=>(W.spatialMetric_positive_det τ y hy).ne') i j).mul
        (dN.clm_apply contDiffOn_const)))
    exact ((E x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have E := chartVolume_weighted_actual G a z zG (W.sym z) (W.neg z hx) jD
  change (∑ i : Ix4,chartPartial (fun y=>D y*a y i) z i)=D z*chartVectorDivergence G a z at E
  rw [Fin.sum_univ_succ,p0,zero_add] at E
  simp_rw [dS] at E
  have F := actualHorizontal_density_divergence_true h (restMassNativeGradient h N) x gPos hD hSym dG
  simp only [actualHorizontal_axes_same_as_intrinsic] at F
  have R : D z=N x*ρ x :=
    rest_mass_true_foliation_spacetime_volume_is_lapse_times_spatial G W.normal W.lapse z Z
      (W.neg z hx) (W.lapsePos z hx) (W.unit z hx) (W.lower z hx)
  rw [R] at E
  have Wρ : 0<ρ x := Real.sqrt_pos_of_pos gPos
  change _=actualHorizontalIntrinsicDivergence h (restMassNativeGradient h N) x
  apply mul_left_cancel₀ Wρ.ne'
  calc
    _=(N x*ρ x)*chartVectorDivergence G a z := by ring
    _=_ := E.symm.trans F

theorem RestActualOriginalMaximalFoliation.produces_original_maximal_lapse_equation
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (τ : ℝ)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈U)
    (e : Ix4→SpaceTimeModel) (en : e 0=W.normal (restTimeWrittenSlice τ x))
    (eS : ∀ i : Ix3,e i.succ 0=0)
    (ortho : ∀ i j,chartB W.metric (restTimeWrittenSlice τ x) (e i) (e j)=normDFrame i j) :
    let z := restTimeWrittenSlice τ x
    let K : Matrix Ix3 Ix3 ℝ := Matrix.of (fun i j=>
      chartB W.metric z (chartCovariantVectorSlot W.metric W.normal z (e i.succ)) (e j.succ))
    restMassNativeLapseLaplacian (W.spatialMetric τ) (W.spatialLapse τ) x=
      restMassOriginalJacobiSource W.metric z e K*(W.spatialLapse τ x) := by
  rw [←W.spacetime_acceleration_divergence_reads_lapse τ x hx,
    W.spacetime_raychaudhuri_zero_vorticity hDim (restTimeWrittenSlice τ x) hx e en eS ortho]
  exact mul_comm _ _

#print axioms RestActualOriginalMaximalFoliation.spatialMetric_positive_det
#print axioms RestActualOriginalMaximalFoliation.spacetime_acceleration_divergence_reads_lapse
#print axioms RestActualOriginalMaximalFoliation.produces_original_maximal_lapse_equation
end
end EMClassification.Tod3.RestHarmonic
