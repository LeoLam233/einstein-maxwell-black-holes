import integration_tod3.RecoveryActualEqualityScalarFromSameDefects
import integration_tod3.RecoveryActualConformalFlux
import integration_tod3.SpinActualPhysicalScalarTransportResidual

/-! After equality, the original E is the orthonormal gradient of
the same u, and the original physical Maxwell divergence reads
through the same coordinate inverse h. In the identical conformal
chart e^{-u} obeys the source-free density Laplacian. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_recovery_raise_same_written_electric_gradient
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (sym : ∀ i j,h x i j=h x j i)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    (actualSpinFrame (h x)).mulVec (actualNativeFrameD h u x)=actualRecoveryGradient h u x := by
  unfold actualNativeFrameD actualNativeFrameCovector actualRecoveryGradient normCutSpatialPartial
  rw [←actual_spin_coframe_times_inverse_metric (h x) sym po,Matrix.mulVec_mulVec,←mul_assoc,
    (actual_spin_coframe_dual_exact (h x) sym po).2,one_mul]

theorem actual_same_closed_Maxwell_E_produces_both_written_harmonic_potentials
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (p n : SpaceModel→ℝ) (E V : SpaceModel→Tangent) (x : SpaceModel) (hx : x∈Ω)
    (PS : ContDiffOn ℝ ∞ p Ω) (NS : ContDiffOn ℝ ∞ n Ω)
    (hs : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (dp : ∀ y∈Ω,actualNativeFrameD h p y=n y • E y)
    (dn : ∀ y∈Ω,actualNativeFrameD h n y=p y • E y)
    (pn : ∀ y∈Ω,0<p y+n y)
    (read : ∀ y∈Ω,V y=(actualSpinFrame (h y)).mulVec (E y))
    (vD : ∀ i,DifferentiableAt ℝ (fun y=>V y i) x)
    (div : actualHorizontalIntrinsicDivergence h V x=0) :
    let u := fun y=>Real.log (p y+n y)
    EqOn E (actualNativeFrameD h u) Ω ∧
    actualRecoveryDensityLaplace h u x=0 ∧
    actualRecoveryDensityLaplace (actualRecoveryMetric h u) (actualRecoveryPotential u) x=0 := by
  intro u
  have uS : ContDiffOn ℝ ∞ u Ω :=
    (PS.add NS).log (fun y hy=>(pn y hy).ne')
  have uD (y : SpaceModel) (hy : y∈Ω) : DifferentiableAt ℝ u y :=
    (uS.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  have Eread (y : SpaceModel) (hy : y∈Ω) : E y=actualNativeFrameD h u y := by
    symm
    exact actual_native_equality_produces_same_log_electric h p n y (E y)
      ((PS.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp))
      ((NS.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)) (dp y hy) (dn y hy) (pn y hy)
  have near : V=ᶠ[𝓝 x]actualRecoveryGradient h u :=
    (O.eventually_mem hx).mono fun y hy=>by
      rw [read y hy,Eread y hy,actual_recovery_raise_same_written_electric_gradient h u y (sy y hy) (po y hy)]
  have H (i : Ix3) :
      (fun y=>actualHorizontalChartDensity h y*V y i)=ᶠ[𝓝 x]
      (fun y=>actualHorizontalChartDensity h y*actualRecoveryGradient h u y i) :=
    near.mono fun y e=>congrArg (fun a : Tangent=>actualHorizontalChartDensity h y*a i) e
  have hD (i j : Ix3) : DifferentiableAt ℝ (fun y=>h y i j) x :=
    ((hs i j).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have hdet : 0<(h x).det := by
    obtain ⟨g,det⟩ := actual_spin_coframe_gram_positive (h x) (sy x hx) (po x hx)
    rw [←g,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos det det
  have hN : ∀ᶠ y in 𝓝 x,(h y).transpose=h y := (O.eventually_mem hx).mono fun y hy=>by
    ext i j
    exact sy y hy j i
  have source : actualRecoveryDensityLaplace h u x=0 := by
    unfold actualRecoveryDensityLaplace
    simp_rw [←(H _).fderiv_eq]
    rw [actualHorizontal_density_divergence_true h V x hdet hD hN vD,div,mul_zero]
  have price (i : Ix3) : DifferentiableAt ℝ
      (fun y=>actualHorizontalChartDensity h y*actualRecoveryGradient h u y i) x :=
    (((actualHorizontal_density_chart_partial h x i hdet hD).1).mul (vD i)).congr_of_eventuallyEq (H i).symm
  have conformal := actual_recovery_same_chart_conformal_harmonic h u x
    ((O.eventually_mem hx).mono fun y hy=>⟨uD y hy,sy y hy,po y hy⟩) price
  rw [source,neg_zero] at conformal
  exact ⟨Eread,source,conformal⟩

#print axioms actual_recovery_raise_same_written_electric_gradient
#print axioms actual_same_closed_Maxwell_E_produces_both_written_harmonic_potentials
end
end EMClassification.Tod3.Recovery