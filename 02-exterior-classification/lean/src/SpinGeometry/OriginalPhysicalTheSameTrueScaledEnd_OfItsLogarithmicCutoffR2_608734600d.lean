import C30RSeatSpin.OriginalPhysicalTheTrueScaledCylindersPayTheirActualLogarithmicJetAndSameVolumeSlabWithoutAddingToTheGaussAtlasR2
import C30RSeatSpin.OriginalPhysicalTheActualFinalSectionRechartsItsSameMetricBothTwoFormsAndKillingShiftOntoEachTrueScaledEnd
import integration_tod3.SpinActualTheOriginalSpinCoframeReadsTheTrueUnscaledCylindricalHeightUsingOnlyTheInverseMetric

/-! A real scaled end coordinate need not carry its own Spin frame.
The quadratic norm computed there is the same actual intrinsic
gradient norm in the existing Spin lift. Its bound only uses the
original inverse spatial metric and the actual logarithmic reading. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix Tod4 SpinClifford RestHarmonic SpinEnd Recovery PairedGeometry
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6700000

variable {Q : Type*} [TopologicalSpace Q] {A : ActualSpatialMetricAtlas Q}

theorem the_actual_spin_gradient_of_the_same_log_depth_is_bounded_by_the_true_scaled_inverse_metric_on_each_genuine_end_chart
    (F : ActualC30RMarkedSpinLift A) (e : OpenPartialHomeomorph Q SpaceModel)
    (x : Q) (xe : x∈e.source) (φ : Q→ℝ)
    (φd : DifferentiableAt ℝ (φ ∘ (A.chart x).symm) (A.chart x x))
    (fs : DifferentiableAt ℝ (A.chart x ∘ e.symm) (e x))
    (h' : SpinRealMatrix) (hp : 0<h'.det) (K : ℝ) (Kp : 0≤K)
    (Kinv : ∀i j,|h'⁻¹ i j|≤K)
    (W : Set SpaceModel) (Wo : IsOpen W) (xW : e x∈W)
    (r a : ℝ) (rp : 0<r) (ap : 0<a) (ax : a≤e x 0)
    (read : EqOn (φ ∘ e.symm) (fun y=>-Real.log (r*y 0)) W) :
    let h := A.metric x (A.chart x x)
    let J := actualSpatialTransferMatrix (fderiv ℝ (A.chart x ∘ e.symm) (e x))
    h'=J.transpose*h*J →
    let w := F.nativeScalarGradient x (φ ∘ (A.chart x).symm) (A.chart x x)
    dot w w≤9*K*(a⁻¹)^2 := by
  intro h J met w
  let p := A.chart x
  let z := e x
  let y := p x
  let G := p ∘ e.symm
  let D := fderiv ℝ G z
  let u := normCutSpatialPartial (φ ∘ e.symm) z
  let d := normCutSpatialPartial (φ ∘ p.symm) y
  have yp : y∈p.target := p.map_source (A.memSource x)
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr (A.metricPositive x _ yp).ne'
  have ju : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro no
    have K := congrArg Matrix.det met
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,no,zero_mul,zero_mul] at K
    exact hp.ne' K
  have eq : G z=y := congrArg (p : Q→SpaceModel) (e.left_inv xe)
  have near : ∀ᶠ t in 𝓝 z,e.symm t∈p.source := by
    have X := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source xe))).tendsto
    rw [e.left_inv xe] at X
    exact X.eventually (p.open_source.mem_nhds (A.memSource x))
  have germ : φ ∘ e.symm=ᶠ[𝓝 z](φ ∘ p.symm) ∘ G := near.mono (fun t ht=>by
    change φ (e.symm t)=φ (p.symm (p (e.symm t)))
    rw [p.left_inv ht])
  have gs : DifferentiableAt ℝ (φ ∘ p.symm) (G z) := by rw [eq];exact φd
  have jet := (gs.hasFDerivAt.comp z fs.hasFDerivAt).fderiv
  rw [←germ.fderiv_eq] at jet
  have cov : u=J.transpose.mulVec d := by
    funext i
    unfold u normCutSpatialPartial
    rw [jet]
    change fderiv ℝ (φ ∘ p.symm) (G z) (D (endUnitAxis i))=
      ∑k : Ix3,J k i*d k
    rw [eq,←sum_smul_endUnitAxis (D (endUnitAxis i)),map_sum]
    simp only [map_smul,smul_eq_mul,J,actual_spatial_transfer_axis]
    rfl
  have raise : J.mulVec (h'⁻¹.mulVec u)=h⁻¹.mulVec d := by
    rw [cov]
    exact rest_mass_spatial_raising_same_Gram_recharts h h' J hu ju met d
  have qread : spinPhysicalQuadratic h'⁻¹ u=spinPhysicalQuadratic h⁻¹ d := by
    rw [actual_spin_physical_quadratic_reads_dot_mulVec,actual_spin_physical_quadratic_reads_dot_mulVec]
    calc
      _=dot3 (J.transpose.mulVec d) (h'⁻¹.mulVec u) := by rw [←cov]
      _=dot3 d (J.mulVec (h'⁻¹.mulVec u)) := actual_spin_transpose_pairing_mulVec J d _
      _=_ := by rw [raise]
  have wq := actual_spin_any_native_registered_coframe_gives_the_inverse_physical_metric_price_of_a_scalar_jet
    F x (φ ∘ p.symm) y yp
  change dot w w=spinPhysicalQuadratic h⁻¹ d at wq
  rw [wq,←qread]
  have V := the_actual_logarithmic_depth_uses_only_one_bounded_radial_derivative_on_the_true_fixed_ratio_annulus
    (φ ∘ e.symm) W Wo (e x) xW r a rp ap ax read
  exact (le_abs_self _).trans
    (actual_spin_outer_bounded_cartesian_physical_quadratic h'⁻¹ u K a⁻¹ Kp (inv_nonneg.mpr ap.le) Kinv V)

#print axioms the_actual_spin_gradient_of_the_same_log_depth_is_bounded_by_the_true_scaled_inverse_metric_on_each_genuine_end_chart
end
end EMClassification.Tod3.C30RSeatFlux
