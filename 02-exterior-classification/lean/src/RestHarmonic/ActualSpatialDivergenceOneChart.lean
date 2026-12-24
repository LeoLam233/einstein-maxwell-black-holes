import integration_tod3.RestActualSpatialDivergenceCutoff

/-! Single-chart compact Stokes for a genuinely global vector cutoff.
The global scalar is forced to agree with the integral of the true
written density: no independent Stokes assumption or artificial
chart edge remains. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ContinuousLinearMap
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem RestActualSpatialDivergenceField.cutoff_one_chart_integral_zero
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [T2Space M] [SecondCountableTopology M]
    {A : ActualSpatialMetricAtlas M} (W : RestActualSpatialDivergenceField A)
    (p : M) (φ : M→ℝ) (φs : restActualSpatialWrittenSmooth A φ)
    (φK : HasCompactSupport φ) (φp : tsupport φ⊆(A.chart p).source) :
    (∫ x,(W.cutoff φ φs).divergence x ∂A.volume)=0 := by
  let e := A.chart p
  let K := e '' tsupport φ
  let B := W.cutoff φ φs
  let ρ := actualHorizontalChartDensity (A.metric p)
  let C := fun i : Ix3=>e.target.indicator (fun y=>ρ y*B.vector p y i)
  have Kc : IsCompact K := φK.image_of_continuousOn (e.continuousOn.mono φp)
  have Ksub : K⊆e.target := by
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (φp hx)
  have cs (i : Ix3) : tsupport (C i)⊆K := by
    apply closure_minimal _ Kc.isClosed
    intro y hy
    rw [mem_support] at hy
    by_cases yp : y∈e.target
    · refine ⟨e.symm y,?_,e.right_inv yp⟩
      by_contra no
      have Z : φ (e.symm y)=0 := image_eq_zero_of_notMem_tsupport no
      apply hy
      rw [show C i y=ρ y*B.vector p y i from indicator_of_mem yp _]
      change ρ y*(φ (e.symm y) • W.vector p y) i=0
      rw [Z,zero_smul]
      change ρ y*0=0
      rw [mul_zero]
    · exact (hy (indicator_of_notMem yp _)).elim
  have Dρ : ContDiffOn ℝ ∞ ρ e.target :=
    (actualMatrix_det_contDiffOn _ _ (A.metricSmooth p)).sqrt
      (fun y hy=>(A.metricPositive p y hy).ne')
  have CV (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>ρ y*B.vector p y i) e.target := by
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    change ContDiffOn ℝ ∞ (fun y=>ρ y*(L ∘ B.vector p) y) e.target
    exact Dρ.mul (L.contDiff.comp_contDiffOn (B.smooth p))
  have E (i : Ix3) (y : SpaceModel) (hy : y∈e.target) :
      (C i)=ᶠ[𝓝 y](fun z=>ρ z*B.vector p z i) := by
    have F : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds hy
    exact F.mono (fun _ h=>indicator_of_mem h _)
  have C₁ (i : Ix3) : ContDiff ℝ 1 (C i) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y∈e.target
    · exact ((((CV i y hy).contDiffAt (e.open_target.mem_nhds hy)).of_le
        (show (1:WithTop ENat)≤∞ by simp))).congr_of_eventuallyEq (E i y hy)
    · have P : y∉tsupport (C i) := fun h=>hy (Ksub (cs i h))
      have F : ∀ᶠ z in 𝓝 y,z∉tsupport (C i) := (isClosed_tsupport (C i)).isOpen_compl.mem_nhds P
      have H : (C i)=ᶠ[𝓝 y](fun _=>(0:ℝ)) := F.mono
        (fun z hz=>by change C i z=0; exact image_eq_zero_of_notMem_tsupport hz)
      exact contDiffAt_const.congr_of_eventuallyEq H
  apply rest_actual_native_spatial_compact_density_divergence_integral_zero A p
    B.divergence B.divContinuous.measurable C C₁
    (fun i=>Kc.of_isClosed_subset (isClosed_tsupport _) (cs i)) (fun i=>(cs i).trans Ksub)
  · intro x hx
    exact W.cutoff_zero_off_tsupport φ φs x (fun h=>hx (φp h))
  · intro y hy
    rw [←B.actual_div p y hy]
    exact Finset.sum_congr rfl (fun i _=>by
      unfold normCutSpatialPartial
      rw [(E i y hy).fderiv_eq])

#print axioms RestActualSpatialDivergenceField.cutoff_one_chart_integral_zero
end
end EMClassification.Tod3.RestHarmonic
