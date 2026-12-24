import integration_tod3.RecoveryActualElectricNormTrueChart
import integration_tod3.RecoveryActualOriginalSpatialNormalChart
import integration_tod3.RecoveryActualRotatingSameElectricHessianZero
import integration_tod3.RecoveryActualConformalCurvaturePhysicalRechart
import integration_tod3.SpinActualSpatialPhysicalDivergence

/-! Remove the normal-coordinate hypothesis from the actual
Bochner conclusion, using the genuine quadratic chart of the
same h. The original electric length, harmonicity, flatness and
Hessian all transport through that same nonlinear rechart. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17500000

theorem actual_recovery_original_chart_parallel_electric_from_same_local_constant_length
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω)
    (flat : ∀ i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j x=0)
    (harm : ∀ y∈Ω,actualRecoveryDensityLaplace h u y=0)
    (w : ℝ) (W : actualRecoveryElectricNormSquared h u=ᶠ[𝓝 x](fun _=>w)) :
    actualRecoveryCovariantHessian h u x=0 := by
  have hS (y : SpaceModel) (hy : y∈Ω) : (h y).transpose=h y :=
    Matrix.ext (fun i j=>S y hy j i)
  have around (y : SpaceModel) (hy : y∈Ω) : ∀ᶠ z in 𝓝 y,(h z).transpose=h z :=
    (O.eventually_mem hy).mono hS
  have hd (y : SpaceModel) (hy : y∈Ω) (a b : Ix3) :=
    ((H a b).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨f,F,f0,Ju,q0,qz⟩ := actual_recovery_native_normal_chart_from_original_spatial_metric h x
    (around x hx) (P x hx) (hd x hx)
  let J := actualChartJacobian f
  let q := actualCoordinatePull f h
  have jf : ∀ a b,ContDiffOn ℝ ∞ (fun y=>J y a b) univ :=
    actual_chartJacobian_smoothOn f univ isOpen_univ F.contDiffOn
  have JE : J=actualSpatialJacobian f := by
    funext y
    ext i j
    change actualChartJacobian f y i j=actualSpatialTransferMatrix (fderiv ℝ f y) i j
    rw [actual_axis_jacobian f y (F.differentiable (by simp) y),actual_spatial_transfer_axis]
  have JC : ContinuousAt (fun y=>(J y).det) (0:SpaceModel) := by
    rw [JE]
    exact actual_spatial_jacobian_det_continuousAt f 0 (F.contDiffAt.of_le (by simp))
  have JN : ∀ᶠ y in 𝓝 (0:SpaceModel),IsUnit (J y).det :=
    (JC.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (show (J 0).det∉({0}:Set ℝ) from isUnit_iff_ne_zero.mp Ju))).mono fun _ v=>isUnit_iff_ne_zero.mpr v
  have fΩ : ∀ᶠ y in 𝓝 (0:SpaceModel),f y∈Ω :=
    F.continuous.continuousAt.eventually (O.eventually_mem (f0.symm ▸ hx))
  have C : ∀ᶠ y in 𝓝 (0:SpaceModel),actualRecoveryElectricNormSquared h u (f y)=w := by
    have y : actualRecoveryElectricNormSquared h u=ᶠ[𝓝 (f 0)](fun _=>w) := by rwa [f0]
    exact F.continuous.continuousAt.eventually y
  have choose : {y : SpaceModel|f y∈Ω ∧ IsUnit (J y).det ∧
      actualRecoveryElectricNormSquared h u (f y)=w}∈𝓝 (0:SpaceModel) :=
    fΩ.and (JN.and C)
  obtain ⟨V,sub,Vo,zV⟩ := mem_nhds_iff.mp choose
  have vΩ : MapsTo f V Ω := fun y hy=>(sub hy).1
  have vJ (y : SpaceModel) (hy : y∈V) : IsUnit (J y).det := (sub hy).2.1
  have c (y : SpaceModel) (hy : y∈V) : actualRecoveryElectricNormSquared h u (f y)=w := (sub hy).2.2
  have hj (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>J y a b) V := (jf a b).mono (Set.subset_univ V)
  have Hf (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>h (f y) a b) V := (H a b).comp F.contDiffOn vΩ
  have qs (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>q y a b) V :=
    actual_spatial_matrix_mul_smoothOn _ J V
      (actual_spatial_matrix_mul_smoothOn (fun y=>(J y).transpose) (h∘f) V
        (fun a b=>hj b a) Hf) hj a b
  have qS (y : SpaceModel) (hy : y∈V) : (q y).transpose=q y := by
    change ((J y).transpose*h (f y)*J y).transpose=(J y).transpose*h (f y)*J y
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hS (f y) (vΩ hy),mul_assoc]
  have s (y : SpaceModel) (hy : y∈V) (i j : Ix3) : q y i j=q y j i :=
    congrFun (congrFun (qS y hy) j) i
  have p (y : SpaceModel) (hy : y∈V) : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (q y) v :=
    actual_spatial_metric_pull_positive (h (f y)) (J y) (vJ y hy) (P (f y) (vΩ hy))
  have D (y : SpaceModel) (hy : y∈V) : IsUnit (h (f y)).det :=
    actual_native_spin_h_det_unit _ (S _ (vΩ hy)) (P _ (vΩ hy))
  have Fflat : ∀ i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric q (u∘f)) i j 0=0 :=
    actual_recovery_same_conformal_flatness_receipt_through_overlap q h (u∘f) u f V Ω Vo O
      F.contDiffOn vΩ vJ H U S P 0 zV Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      (fun i j=>by rw [f0]; exact flat i j)
  have Qharm (y : SpaceModel) (hy : y∈V) : actualRecoveryDensityLaplace q (u∘f) y=0 :=
    (actual_recovery_original_harmonic_pulls_into_same_real_chart Ω V O Vo h f u H U S P
      F.contDiffOn vΩ vJ y hy).2 (harm _ (vΩ hy))
  have Qconst : EqOn (actualRecoveryElectricNormSquared q (u∘f)) (fun _=>w) V := by
    intro y hy
    exact (actual_recovery_same_electric_length_nonlinear_pull h f u y (F.differentiable (by simp) y)
      ((U.contDiffAt (O.mem_nhds (vΩ hy))).differentiableAt (by simp)) (vJ y hy) (D y hy)).trans (c y hy)
  have Z : actualRecoveryCovariantHessian q (u∘f) 0=0 :=
    actual_native_normal_rotating_same_field_Bochner_Hessian_zero V Vo q (u∘f)
      qs (U.comp F.contDiffOn vΩ) s p 0 zV q0 qz Fflat Qharm w Qconst
  have E : actualRecoveryCovariantHessian q (u∘f) 0=
      (J 0).transpose*actualRecoveryCovariantHessian h u (f 0)*J 0 :=
    actual_recovery_covariant_original_Hessian_same_real_chart h f u V Ω Vo O 0 zV
      F.contDiffOn vΩ U Ju (around _ (vΩ zV)) (D _ zV) (hd _ (vΩ zV))
  have r := (actual_recovery_covariant_Hessian_zero_iff_under_true_congruence _ (J 0) Ju).1 (E.symm.trans Z)
  rwa [f0] at r

#print axioms actual_recovery_original_chart_parallel_electric_from_same_local_constant_length
end
end EMClassification.Tod3.Recovery