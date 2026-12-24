import integration_tod3.SpinActualNativeFaceFlux
import integration_tod3.SpinActualNativeConformalGamma
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4

/-! C30R L5268--5319. In the same spatial chart, the static conformal
metric N²h and V=N⁻¹ produce the negative of the actual density
gradient of u=log N. This is both the conformal harmonic equation
and the signed metric flux identity used on an inner section. -/
namespace EMClassification.Tod3.Recovery
open SpinClifford PairedGeometry EMClassification.Tod4 Filter Set
open scoped Topology BigOperators
noncomputable section

def actualRecoveryGradient (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  ((h x)⁻¹).mulVec (fun i=>fderiv ℝ u x (endUnitAxis i))

def actualRecoveryLapse (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ := Real.exp (u x)

def actualRecoveryPotential (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ := Real.exp (-u x)

def actualRecoveryMetric (h : SpatialCov2) (u : SpaceModel→ℝ) : SpatialCov2 :=
  nativeSpinConformalMetric h (actualRecoveryLapse u)

def actualRecoveryDensityLaplace (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,(fderiv ℝ
    (fun y=>actualHorizontalChartDensity h y*actualRecoveryGradient h u y i) x
    (horizontalSpatialAxis i))

theorem actual_recovery_chart_density_scale (h : SpatialCov2) (N : SpaceModel→ℝ)
    (x : SpaceModel) (p : 0<N x) :
    actualHorizontalChartDensity (nativeSpinConformalMetric h N) x=
      (N x)^3*actualHorizontalChartDensity h x := by
  change Real.sqrt (((N x)^2 • h x).det)=(N x)^3*Real.sqrt (h x).det
  rw [Matrix.det_smul,Fintype.card_fin]
  have E : ((N x)^2)^3=((N x)^3)^2 := by ring
  rw [E,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg p.le _)]

theorem actual_recovery_conformal_gradient
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (ud : DifferentiableAt ℝ u x) (sym : ∀ i j,h x i j=h x j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    actualRecoveryGradient (actualRecoveryMetric h u) (actualRecoveryPotential u) x=
      (-((actualRecoveryLapse u x)^3)⁻¹) • actualRecoveryGradient h u x := by
  let N := actualRecoveryLapse u x
  have np : 0<N := Real.exp_pos _
  have e : Real.exp (-u x)=N⁻¹ := Real.exp_neg _
  have E : fderiv ℝ (actualRecoveryPotential u) x=(-N⁻¹) • fderiv ℝ u x := by
    have D := (ud.hasFDerivAt.neg.exp).fderiv
    change fderiv ℝ (actualRecoveryPotential u) x=Real.exp (-u x) • (-fderiv ℝ u x) at D
    rw [D,e,smul_neg,neg_smul]
  have hu := actual_native_spin_h_det_unit (h x) sym pos
  have su (i j : Ix3) : (N^2 • h x) i j=(N^2 • h x) j i := by
    change N^2*h x i j=N^2*h x j i
    rw [sym i j]
  have pu := actual_native_spin_conformal_metric_positive (h x) N np pos
  have I := native_spin_scaled_metric_inverse (h x) N np.ne' hu
    (actual_native_spin_h_det_unit (N^2 • h x) su pu)
  ext a
  change (((N^2 • h x)⁻¹).mulVec (fun i=>fderiv ℝ (actualRecoveryPotential u) x (endUnitAxis i))) a=_
  rw [I,E]
  change ((((N^2)⁻¹ • (h x)⁻¹).mulVec ((-N⁻¹) • (fun i=>fderiv ℝ u x (endUnitAxis i)))) a)=_
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]
  have K : (N^2)⁻¹*(-N⁻¹)= -(N^3)⁻¹ := by field_simp [np.ne']
  rw [K]
  rfl

theorem actual_recovery_signed_density_gradient
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (ud : DifferentiableAt ℝ u x) (sym : ∀ i j,h x i j=h x j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) (i : Ix3) :
    actualHorizontalChartDensity (actualRecoveryMetric h u) x*
      actualRecoveryGradient (actualRecoveryMetric h u) (actualRecoveryPotential u) x i=
      -(actualHorizontalChartDensity h x*actualRecoveryGradient h u x i) := by
  let N := actualRecoveryLapse u x
  have pn : N≠0 := (Real.exp_pos (u x)).ne'
  rw [actual_recovery_conformal_gradient h u x ud sym pos]
  change actualHorizontalChartDensity (nativeSpinConformalMetric h (actualRecoveryLapse u)) x*
    (-(N^3)⁻¹*actualRecoveryGradient h u x i)=_
  rw [actual_recovery_chart_density_scale h (actualRecoveryLapse u) x (Real.exp_pos _)]
  change N^3*actualHorizontalChartDensity h x*(-(N^3)⁻¹*actualRecoveryGradient h u x i)=_
  field_simp [pn]

theorem actual_recovery_same_chart_conformal_harmonic
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (pr : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ u y ∧ (∀ i j,h y i j=h y j i) ∧
      (∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v))
    (d : ∀ i,DifferentiableAt ℝ
      (fun y=>actualHorizontalChartDensity h y*actualRecoveryGradient h u y i) x) :
    actualRecoveryDensityLaplace (actualRecoveryMetric h u) (actualRecoveryPotential u) x=
      -actualRecoveryDensityLaplace h u x := by
  unfold actualRecoveryDensityLaplace
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have E : (fun y=>actualHorizontalChartDensity (actualRecoveryMetric h u) y*
      actualRecoveryGradient (actualRecoveryMetric h u) (actualRecoveryPotential u) y i)=ᶠ[𝓝 x]
      (fun y=> -(actualHorizontalChartDensity h y*actualRecoveryGradient h u y i)) :=
    pr.mono (fun y Y=>actual_recovery_signed_density_gradient h u y Y.1 Y.2.1 Y.2.2 i)
  have F := (d i).hasFDerivAt.neg.fderiv
  exact congrArg (fun J : SpaceModel→L[ℝ] ℝ=>J (horizontalSpatialAxis i))
    (E.fderiv_eq.trans F)

theorem actual_recovery_same_metric_inner_normal_flux
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (ud : DifferentiableAt ℝ u x) (sym : ∀ i j,h x i j=h x j i)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    nativeSpinFaceMetricArea (actualRecoveryMetric h u x)*
      nativeSpinMetricPair (actualRecoveryMetric h u x)
        (actualRecoveryGradient (actualRecoveryMetric h u) (actualRecoveryPotential u) x)
        (nativeSpinFaceNormal (actualRecoveryMetric h u x)) =
    -(nativeSpinFaceMetricArea (h x) * nativeSpinMetricPair (h x)
      (actualRecoveryGradient h u x) (nativeSpinFaceNormal (h x))) := by
  have sy (i j : Ix3) : actualRecoveryMetric h u x i j=actualRecoveryMetric h u x j i := by
    change (Real.exp (u x))^2*h x i j=(Real.exp (u x))^2*h x j i
    rw [sym i j]
  have P := actual_native_spin_conformal_metric_positive (h x) (Real.exp (u x)) (Real.exp_pos _) pos
  rw [actual_native_spin_face_flux _ sy P,actual_native_spin_face_flux _ sym pos]
  exact actual_recovery_signed_density_gradient h u x ud sym pos 2

#print axioms actual_recovery_chart_density_scale
#print axioms actual_recovery_conformal_gradient
#print axioms actual_recovery_same_chart_conformal_harmonic
#print axioms actual_recovery_same_metric_inner_normal_flux
end
end EMClassification.Tod3.Recovery
