import integration_tod3.RecoveryActualConformalFlux
import integration_tod3.RecoveryActualGreenWeakCurrent
import integration_tod3.SpinActualSpatialPhysicalDivergence

/-! The potential N⁻¹ in the developed Cartesian chart is the
same physical potential as on the original section. Its native
Euclidean Laplacian vanishes by the exact pullback of the true
conformal density current; it is not introduced as separate
harmonic data in the Green proof. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoveryFlatMetric : SpatialCov2 := fun _=>1

theorem actual_recovery_flat_gradient_slot
    (V : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) :
    actualRecoveryGradient actualRecoveryFlatMetric V x i=normCutSpatialPartial V x i := by
  unfold actualRecoveryGradient actualRecoveryFlatMetric
  have U : IsUnit (1:SpinRealMatrix).det := by simp
  have Q := Matrix.nonsing_inv_mul (1:SpinRealMatrix) U
  rw [Matrix.mul_one] at Q
  rw [Q,Matrix.one_mulVec]
  rfl

theorem actual_recovery_flat_density_divergence
    (V : SpaceModel→ℝ) (x : SpaceModel) :
    actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent actualRecoveryFlatMetric
        (actualRecoveryGradient actualRecoveryFlatMetric V)) x=
      actualMPWrittenLaplacian V x := by
  have D (y : SpaceModel) : actualHorizontalChartDensity actualRecoveryFlatMetric y=1 := by
    simp [actualHorizontalChartDensity,actualRecoveryFlatMetric]
  have E (i : Ix3) : (fun y=>actualNativeSpatialVolumeCurrent actualRecoveryFlatMetric
    (actualRecoveryGradient actualRecoveryFlatMetric V) y i)=(fun y=>normCutSpatialPartial V y i) := by
    funext y
    change actualHorizontalChartDensity actualRecoveryFlatMetric y*
      actualRecoveryGradient actualRecoveryFlatMetric V y i=_
    rw [D,one_mul,actual_recovery_flat_gradient_slot]
  simp only [actualMPWrittenLaplacian,actualSpatialCoordinateDivergence,E]

theorem actual_recovery_flat_gradient_pullback
    (F : SpaceModel→SpaceModel) (V : SpaceModel→ℝ) (x : SpaceModel)
    (fd : DifferentiableAt ℝ F x) (vd : DifferentiableAt ℝ V (F x))
    (U : IsUnit (actualSpatialJacobian F x).det) :
    actualRecoveryGradient (actualNativeSpatialMetricPull actualRecoveryFlatMetric F) (V ∘ F) x=
      actualNativeSpatialVectorPull F (actualRecoveryGradient actualRecoveryFlatMetric V) x := by
  let J := actualSpatialJacobian F x
  let q : Tangent := fun i=>normCutSpatialPartial V (F x) i
  let h : SpinRealMatrix := J.transpose*J
  have hh : actualNativeSpatialMetricPull actualRecoveryFlatMetric F x=h := by
    change J.transpose*1*J=h
    rw [Matrix.mul_one]
  have A : (fun i=>normCutSpatialPartial (V ∘ F) x i)=J.transpose.mulVec q := by
    funext i
    change normCutSpatialPartial (fun y=>V (F y)) x i=_
    rw [actual_spatial_chart_directional_chain F V x fd vd i]
    rfl
  have H : IsUnit h.det := by
    unfold h
    rw [Matrix.det_mul,Matrix.det_transpose]
    exact U.mul U
  have qeq : actualRecoveryGradient actualRecoveryFlatMetric V (F x)=q :=
    funext (actual_recovery_flat_gradient_slot V (F x))
  unfold actualRecoveryGradient actualNativeSpatialVectorPull
  change ((actualNativeSpatialMetricPull actualRecoveryFlatMetric F x)⁻¹).mulVec
    (fun i=>normCutSpatialPartial (V ∘ F) x i)=J⁻¹.mulVec (actualRecoveryGradient actualRecoveryFlatMetric V (F x))
  rw [hh,A,qeq]
  have B : h.mulVec (J⁻¹.mulVec q)=J.transpose.mulVec q := by
    rw [Matrix.mulVec_mulVec,show h*J⁻¹=J.transpose from by
      unfold h
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ U,Matrix.mul_one]]
  rw [←B,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ H,Matrix.one_mulVec]

theorem actual_recovery_density_laplace_as_native_divergence
    (h : SpatialCov2) (v : SpaceModel→ℝ) (x : SpaceModel) :
    actualRecoveryDensityLaplace h v x=
      actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent h (actualRecoveryGradient h v)) x := by
  simp only [actualRecoveryDensityLaplace,actualSpatialCoordinateDivergence,actualNativeSpatialVolumeCurrent,
    normCutSpatialPartial,actualHorizontal_axes_same_as_intrinsic,Pi.smul_apply,smul_eq_mul]

theorem actual_recovery_written_potential_harmonic_developed
    (h : SpatialCov2) (u V : SpaceModel→ℝ) (F : SpaceModel→SpaceModel) (x : SpaceModel)
    (onlyH : ∀ᶠ y in 𝓝 x,actualRecoveryMetric h u y=(actualNativeSpatialMetricPull actualRecoveryFlatMetric F) y)
    (onlyV : actualRecoveryPotential u=ᶠ[𝓝 x](V ∘ F))
    (hf : ContDiffAt ℝ 2 F x) (uJ : IsUnit (actualSpatialJacobian F x).det)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ V (F y) ∧
      IsUnit (actualSpatialJacobian F y).det)
    (VS : ContDiffAt ℝ 2 V (F x))
    (pr : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ u y ∧ (∀ i j,h y i j=h y j i) ∧
      (∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v))
    (d : ∀ i,DifferentiableAt ℝ
      (fun y=>actualHorizontalChartDensity h y*actualRecoveryGradient h u y i) x)
    (Δu : actualRecoveryDensityLaplace h u x=0) :
    actualMPWrittenLaplacian V (F x)=0 := by
  let g := actualRecoveryMetric h u
  let v := actualRecoveryPotential u
  let q := actualRecoveryGradient actualRecoveryFlatMetric V
  let gF := actualNativeSpatialMetricPull actualRecoveryFlatMetric F
  let C := actualNativeSpatialVolumeCurrent g (actualRecoveryGradient g v)
  let D := actualNativeSpatialVolumeCurrent gF (actualNativeSpatialVectorPull F q)
  have E : C=ᶠ[𝓝 x] D := by
    have P : ∀ᶠ y in 𝓝 x,actualRecoveryPotential u=ᶠ[𝓝 y](V ∘ F) :=
      eventually_eventually_nhds.2 onlyV
    filter_upwards [onlyH,P,near] with y hy fv jy
    change g y=gF y at hy
    change v=ᶠ[𝓝 y](V ∘ F) at fv
    change actualHorizontalChartDensity g y • actualRecoveryGradient g v y=
      actualHorizontalChartDensity gF y • actualNativeSpatialVectorPull F q y
    have hc : actualHorizontalChartDensity g y=actualHorizontalChartDensity gF y := by
      change Real.sqrt (g y).det=Real.sqrt (gF y).det
      rw [hy]
    have gr : actualRecoveryGradient g v y=actualRecoveryGradient gF (V ∘ F) y := by
      unfold actualRecoveryGradient
      rw [hy,fv.fderiv_eq]
    rw [hc,gr,actual_recovery_flat_gradient_pullback F V y jy.1 jy.2.1 jy.2.2]
  have E' : actualSpatialCoordinateDivergence C x=actualSpatialCoordinateDivergence D x := by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have F₁ : (fun y=>C y i)=ᶠ[𝓝 x](fun y=>D y i) := E.mono (fun y e=>congrFun e i)
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) F₁.fderiv_eq
  have dV (i : Ix3) : DifferentiableAt ℝ (fun y=>actualNativeSpatialVolumeCurrent actualRecoveryFlatMetric q y i)
    (F x) := by
    have f : (fun y=>actualNativeSpatialVolumeCurrent actualRecoveryFlatMetric q y i)=
      (fun y=>normCutSpatialPartial V y i) := by
      funext y
      change Real.sqrt (1:SpinRealMatrix).det*actualRecoveryGradient actualRecoveryFlatMetric V y i=_
      rw [Matrix.det_one,Real.sqrt_one,one_mul,actual_recovery_flat_gradient_slot]
    rw [f]
    exact (((VS.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const :
      ContDiffAt ℝ 1 (fun y=>normCutSpatialPartial V y i) (F x))).differentiableAt one_ne_zero
  have R := actual_native_physical_density_Divergence_rechart actualRecoveryFlatMetric F q x hf
    (isUnit_iff_ne_zero.mp uJ) (Eventually.of_forall (fun y=>by simp [actualRecoveryFlatMetric])) dV
  have Z := actual_recovery_same_chart_conformal_harmonic h u x pr d
  rw [Δu,neg_zero,actual_recovery_density_laplace_as_native_divergence] at Z
  change actualSpatialCoordinateDivergence C x=0 at Z
  change actualSpatialCoordinateDivergence D x=_ at R
  rw [E',R,actual_recovery_flat_density_divergence] at Z
  have det : (fderiv ℝ F x).det≠0 := fun h=> (isUnit_iff_ne_zero.mp uJ)
    ((actual_spatial_transfer_det (fderiv ℝ F x)).trans h)
  exact (mul_eq_zero.mp Z).resolve_left (abs_ne_zero.mpr det)

#print axioms actual_recovery_flat_gradient_pullback
#print axioms actual_recovery_density_laplace_as_native_divergence
#print axioms actual_recovery_written_potential_harmonic_developed
end
end EMClassification.Tod3.Recovery
