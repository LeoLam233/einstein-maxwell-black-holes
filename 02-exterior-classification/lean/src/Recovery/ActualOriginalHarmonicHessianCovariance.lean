import integration_tod3.RecoveryActualNativeCovectorHessianPull
import integration_tod3.RecoveryActualLocalHessianHarmonicTrace
import integration_tod3.RecoveryActualRotationTwoFormNorm

/-! Actual Maxwell harmonicity and vanishing of the true
Hessian survive changing the original spatial chart. The
density factor changes, so the statement transports its
vanishing through the actual scalar Hessian trace. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000

theorem actual_original_Hessian_trace_is_true_matrix_trace
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (S : (h x).transpose=h x) :
    actualRecoveryHessianTrace h u x=
      Matrix.trace ((h x)⁻¹*actualRecoveryCovariantHessian h u x) := by
  have S' : ((h x)⁻¹).transpose=(h x)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
  have R (a b : Ix3) : ((h x)⁻¹) a b=((h x)⁻¹) b a := congrFun (congrFun S' b) a
  unfold actualRecoveryHessianTrace Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _=>by rw [R j i]

theorem actual_recovery_covariant_Hessian_zero_iff_under_true_congruence
    (D J : SpinRealMatrix) (u : IsUnit J.det) :
    J.transpose*D*J=0 ↔ D=0 := by
  constructor
  · intro Z
    have Ut : IsUnit J.transpose.det := by simpa only [Matrix.det_transpose] using u
    calc
      D=(J.transpose)⁻¹*(J.transpose*D*J)*J⁻¹ := by
        calc
          _=((J.transpose)⁻¹*J.transpose)*D*(J*J⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ Ut,Matrix.mul_nonsing_inv _ u,one_mul,mul_one]
          _=_ := by noncomm_ring
      _=0 := by rw [Z,mul_zero,zero_mul]
  · intro E
    rw [E,mul_zero,zero_mul]

theorem actual_recovery_original_harmonic_pulls_into_same_real_chart
    (Ω V : Set SpaceModel) (O : IsOpen Ω) (Vopen : IsOpen V)
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,g y a b=g y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g y) v)
    (F : ContDiffOn ℝ ∞ f V) (FΩ : MapsTo f V Ω)
    (hJ : ∀ y∈V,IsUnit (actualChartJacobian f y).det)
    (x : SpaceModel) (hx : x∈V) :
    actualRecoveryDensityLaplace (actualCoordinatePull f g) (u∘f) x=0 ↔
    actualRecoveryDensityLaplace g u (f x)=0 := by
  let q := actualCoordinatePull f g
  let J := actualChartJacobian f
  have Js (i j : Ix3) := actual_chartJacobian_smoothOn f V Vopen F i j
  have K (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>g (f y) i j) V := (H i j).comp F FΩ
  have qs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>q y i j) V :=
    actual_spatial_matrix_mul_smoothOn _ J V
      (actual_spatial_matrix_mul_smoothOn (fun y=>(J y).transpose) (g∘f) V
        (fun i j=>Js j i) K) Js i j
  have gSym (y : SpaceModel) (hy : y∈Ω) : (g y).transpose=g y :=
    Matrix.ext (fun i j=>S y hy j i)
  have qSym (y : SpaceModel) (hy : y∈V) : (q y).transpose=q y := by
    change ((J y).transpose*g (f y)*J y).transpose=(J y).transpose*g (f y)*J y
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,gSym (f y) (FΩ hy),mul_assoc]
  have qS (y : SpaceModel) (hy : y∈V) (i j : Ix3) : q y i j=q y j i :=
    congrFun (congrFun (qSym y hy) j) i
  have qP (y : SpaceModel) (hy : y∈V) :
    ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (q y) v :=
    actual_spatial_metric_pull_positive (g (f y)) (J y) (hJ y hy) (P (f y) (FΩ hy))
  have hG : ∀ᶠ y in 𝓝 (f x),(g y).transpose=g y :=
    (O.eventually_mem (FΩ hx)).mono gSym
  have hG0 := actual_native_spin_h_det_unit (g (f x)) (S _ (FΩ hx)) (P _ (FΩ hx))
  have hGd (i j : Ix3) :=
    ((H i j).contDiffAt (O.mem_nhds (FΩ hx))).differentiableAt (by simp)
  have E : actualRecoveryCovariantHessian q (u∘f) x= (J x).transpose*
      actualRecoveryCovariantHessian g u (f x)*J x :=
    actual_recovery_covariant_original_Hessian_same_real_chart g f u V Ω Vopen O x hx
      F FΩ U (hJ x hx) hG hG0 hGd
  have T : actualRecoveryHessianTrace q (u∘f) x=actualRecoveryHessianTrace g u (f x) := by
    rw [actual_original_Hessian_trace_is_true_matrix_trace q (u∘f) x (qSym x hx),
      actual_original_Hessian_trace_is_true_matrix_trace g u (f x) (gSym _ (FΩ hx)),E]
    exact actual_spatial_ricci_scalar_contraction_of_metric_pull (g (f x)) (J x)
      (actualRecoveryCovariantHessian g u (f x)) (hJ x hx) hG0
  have p₀ (h : SpinRealMatrix) (S : ∀ i j,h i j=h j i)
      (P : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) : 0<h.det := by
    obtain ⟨M,M0⟩ := actual_spin_coframe_gram_positive h S P
    rw [←M,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos M0 M0
  have qd : actualHorizontalChartDensity q x≠0 :=
    (Real.sqrt_pos.2 (p₀ (q x) (qS x hx) (qP x hx))).ne'
  have gd : actualHorizontalChartDensity g (f x)≠0 :=
    (Real.sqrt_pos.2 (p₀ (g (f x)) (S _ (FΩ hx)) (P _ (FΩ hx)))).ne'
  change actualRecoveryDensityLaplace q (u∘f) x=0↔_
  rw [actual_harmonic_density_true_covariant_trace_same_open_chart V Vopen q (u∘f)
    qs (U.comp F FΩ) qS qP x hx,T,
    actual_harmonic_density_true_covariant_trace_same_open_chart Ω O g u H U S P (f x) (FΩ hx),
    mul_eq_zero,mul_eq_zero]
  simp only [qd,gd,false_or]

#print axioms actual_original_Hessian_trace_is_true_matrix_trace
#print axioms actual_recovery_covariant_Hessian_zero_iff_under_true_congruence
#print axioms actual_recovery_original_harmonic_pulls_into_same_real_chart
end
end EMClassification.Tod3.Recovery