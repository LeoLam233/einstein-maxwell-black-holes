import integration_tod3.RecoveryActualClockVaryingOuterSpheresTransportFlux
import integration_tod3.SpinActualNativeCompactMetricExtension

/-! The charged Maxwell field need not extend smoothly through any center.
Only its restriction to a compact pole-free radial shell swept by the actual
clock-varying spheres enters Stokes. Global smooth representatives are
constructed and discarded; field values and exterior derivatives on the
original worldtube are unchanged. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric ConverseGlue ChartCovariance StationaryRicci MPCenters SpinClifford
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "E" => SpaceTimeModel

theorem actual_recovery_compact_pole_free_shell_has_smooth_spacetime_two_representative
    (K Ω : Set SpaceModel) (cK : IsCompact K) (o : IsOpen Ω) (sub : K⊆Ω)
    (B : Cov2) (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (actualSingleCoulombSpatialProjection ⁻¹' Ω))
    (alt : ∀ z,actualSingleCoulombSpatialProjection z∈Ω→(B z).transpose= -B z) :
    ∃ C : Cov2,(∀ i j,ContDiff ℝ ∞ (fun z=>C z i j)) ∧ (∀ z,(C z).transpose= -C z) ∧
      ∀ z,actualSingleCoulombSpatialProjection z∈K→C=ᶠ[𝓝 z]B := by
  obtain ⟨χ,CS,_,cs,_,one⟩ := actual_native_compact_spatial_plateau cK o sub
  let π := actualSingleCoulombSpatialProjection
  let C : Cov2 := fun z=>χ (π z) • B z
  have off (z : E) (hz : π z∉Ω) : χ (π z)=0 := image_eq_zero_of_notMem_tsupport (fun v=>hz (cs v))
  refine ⟨C,?_,?_,?_⟩
  · intro i j
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : π z∈Ω
    · exact (CS.contDiffAt.comp z π.contDiff.contDiffAt).mul ((Bs i j).contDiffAt ((o.preimage π.continuous).mem_nhds hz))
    · have H : π z∉tsupport χ := fun v=>hz (cs v)
      have R : ∀ᶠ w in 𝓝 z,π w∉tsupport χ :=
        π.continuous.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds H)
      have ev : (fun w=>C w i j)=ᶠ[𝓝 z](fun _=>0) := R.mono fun w hw=>by
        change χ (π w)*B w i j=0
        rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq ev
  · intro z
    by_cases hz : π z∈Ω
    · change (χ (π z) • B z).transpose= -(χ (π z) • B z)
      rw [Matrix.transpose_smul,alt z hz,smul_neg]
    · simp [C,off z hz]
  · intro z hz
    have R := (one.filter_mono (nhds_le_nhdsSet hz)).comp_tendsto (π.continuous.continuousAt : ContinuousAt π z)
    filter_upwards [R] with v hv
    change χ (π v)=1 at hv
    change χ (π v) • B v=B v
    rw [hv,one_smul]

theorem actual_recovery_exterior_derivative_from_same_spacetime_two_germ
    {B C : Cov2} {z : E} (same : C=ᶠ[𝓝 z]B) (i j k : Ix4) :
    exteriorDerivative C z i j k=exteriorDerivative B z i j k := by
  have D (a b c : Ix4) : chartPartial (fun y=>C y b c) z a=chartPartial (fun y=>B y b c) z a := by
    have ev : (fun y=>C y b c)=ᶠ[𝓝 z](fun y=>B y b c) := same.mono fun _ h=>congrArg (fun V : Matrix Ix4 Ix4 ℝ=>V b c) h
    exact congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L (eAxis a)) ev.fderiv_eq
  simp only [exteriorDerivative,D]

theorem actual_recovery_selected_original_clock_sphere_flux_with_singular_centers
    {I : Type*} [Finite I] (P : I→SpaceModel) (τ : SpaceModel→ℝ) (W : SpaceModel→SpaceModel)
    (r M : ℝ) (r0 : 0<r) (m0 : 0≤M)
    (T : ∀ θ φ,ContDiffAt ℝ ∞ τ (r • angularDirection θ φ))
    (S : ∀ θ φ,ContDiffAt ℝ ∞ W (r • angularDirection θ φ))
    (near : ∀ θ : C30RDevelopedSphere,‖W (r • θ.val)-r • θ.val‖≤M)
    (far : ∀ i,M+‖P i‖<r)
    (B : Cov2) (Bs : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) (actualSingleCoulombSpatialProjection ⁻¹' (range P)ᶜ))
    (alt : ∀ z,actualSingleCoulombSpatialProjection z∉range P→(B z).transpose= -B z)
    (closed : ∀ z,actualSingleCoulombSpatialProjection z∉range P→∀i j k,exteriorDerivative B z i j k=0) :
    let f := actualRecoveryClockVaryingMPHomotopy τ W ∘ actualRecoveryAngularCylinderMap r
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 1) 1 2)=
      (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f B (actualAngularParameters θ φ 0) 1 2) := by
  intro f
  let K := closedBall (0:SpaceModel) (r+M)∩{x : SpaceModel | r-M≤‖x‖}
  let π := actualSingleCoulombSpatialProjection
  have kc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have around (y : SpaceModel) : y∈K ↔ ‖y‖∈Icc (r-M) (r+M) := by
    change y∈closedBall (0:SpaceModel) (r+M) ∧ r-M≤‖y‖ ↔ r-M≤‖y‖ ∧ ‖y‖≤r+M
    rw [mem_closedBall,dist_zero_right,and_comm]
  have sub : K⊆(range P)ᶜ := by
    intro z hz
    rintro ⟨i,eq⟩
    have lo := ((around z).mp hz).1
    rw [←eq] at lo
    linarith only [lo,far i]
  obtain ⟨C,Cs,Ca,agree⟩ := actual_recovery_compact_pole_free_shell_has_smooth_spacetime_two_representative K
    (range P)ᶜ kc (finite_range P).isClosed.isOpen_compl sub B Bs alt
  have R := actual_recovery_original_clock_and_development_closed_two_flux P τ W r M r0 m0 T S near far C Cs Ca
    (fun z hz h i j k=>(actual_recovery_exterior_derivative_from_same_spacetime_two_germ (agree z ((around _).mpr h)) i j k).trans (closed z hz i j k))
  have read (s : unitInterval) (θ φ : ℝ) :
      actualCoordinatePull f C (actualAngularParameters θ φ s)=actualCoordinatePull f B (actualAngularParameters θ φ s) := by
    let z := actualAngularParameters θ φ s
    have ev := agree (f z) ((around _).mpr (actual_recovery_clock_varying_tube_stays_in_same_radial_shell τ W r M r0 near θ φ s))
    change (actualChartJacobian f z).transpose*C (f z)*actualChartJacobian f z=
      (actualChartJacobian f z).transpose*B (f z)*actualChartJacobian f z
    rw [ev.self_of_nhds]
  have ends (s : unitInterval) : (fun θ φ=>actualCoordinatePull f C (actualAngularParameters θ φ s) 1 2)=
      (fun θ φ=>actualCoordinatePull f B (actualAngularParameters θ φ s) 1 2) :=
    funext fun θ=>funext fun φ=>congrArg (fun V : Matrix Ix4 Ix4 ℝ=>V 1 2) (read s θ φ)
  change (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f C (actualAngularParameters θ φ (1:unitInterval)) 1 2)=
    (∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,actualCoordinatePull f C (actualAngularParameters θ φ (0:unitInterval)) 1 2) at R
  exact (congrArg (fun H : ℝ→ℝ→ℝ=>∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,H θ φ) (ends 1)).symm.trans
    (R.trans (congrArg (fun H : ℝ→ℝ→ℝ=>∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,H θ φ) (ends 0)))

#print axioms actual_recovery_compact_pole_free_shell_has_smooth_spacetime_two_representative
#print axioms actual_recovery_exterior_derivative_from_same_spacetime_two_germ
#print axioms actual_recovery_selected_original_clock_sphere_flux_with_singular_centers
end
end EMClassification.Tod3.Recovery
