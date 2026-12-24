import integration_tod3.RecoveryActualNormalHessianJetTrace
import integration_tod3.RecoveryActualNormalRicciHessianCommutator
import integration_tod3.RecoveryActualElectricLengthHessianSameField

/-! C30R rotating branch. From the actual constant length
of the original E, its source-free Maxwell trace and the
same conformal flatness, prove the exact same Hessian
vanishes. Ricci commutation and Bochner are chart identities
here, not extra hypotheses. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 23000000

theorem actual_native_normal_original_Hessian_divergence_reads_same_Ricci
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (C : ∀ y∈Ω,actualRecoveryDensityLaplace h u y=0) (j : Ix3) :
    (∑ i : Ix3,normCutSpatialPartial (fun y=>actualRecoveryCovariantHessian h u y i j) x i)=
      ∑ a : Ix3,spatialNativeRicci h x a j*actualRecoveryLogDifferentialAxis u x a := by
  let B := actualRecoveryCovariantHessian h u
  let e := actualRecoveryLogDifferentialAxis u x
  let G := actualRecoveryGammaAxisJet h x
  let D := fun d i j=>normCutSpatialPartial (fun y=>B y i j) x d
  have th : ∑ i : Ix3,D j i i=0 :=
    actual_native_original_harmonic_Hessian_trace_derivative_zero_normal Ω O h u H U S P x hx h1 h0 C j
  have d (i j k : Ix3) : D k i j=
      normCutSpatialPartial (fun y=>actualRecoveryHessianAxes u y i j) x k-
        ∑ a : Ix3,G k i a j*e a :=
    actual_native_covariant_hessian_normal_derivative_difference Ω O h u H U S P x hx h0 k i j
  have A (i : Ix3) : D i i j-D j i i=∑ a : Ix3,(G j i a i-G i i a j)*e a := by
    rw [d,d,actual_recovery_partial_three_slot_commutes Ω O u U x hx i j]
    simp only [sub_mul,Finset.sum_sub_distrib]
    ring
  have B₀ (a : Ix3) : ∑ i : Ix3,(G j i a i-G i i a j)=spatialNativeRicci h x a j :=
    actual_native_normal_ricci_slot_from_commuted_Gamma_jets Ω O h H S P x hx h1 h0 j a
  change ∑ i : Ix3,D i i j=_
  calc
    _=(∑ i : Ix3,D i i j)-(∑ i : Ix3,D j i i) := by rw [th,sub_zero]
    _=∑ i : Ix3,∑ a : Ix3,(G j i a i-G i i a j)*e a := by rw [←Finset.sum_sub_distrib]; simp_rw [A]
    _=∑ a : Ix3,spatialNativeRicci h x a j*e a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [←Finset.sum_mul,B₀]

theorem actual_native_normal_product_Hessian_gradient_divergence
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0) :
    let B := actualRecoveryCovariantHessian h u x
    let e := actualRecoveryLogDifferentialAxis u x
    let div := fun a=>∑ i : Ix3,normCutSpatialPartial (fun y=>actualRecoveryCovariantHessian h u y i a) x i
    (∑ i : Ix3,normCutSpatialPartial (fun y=>actualRecoveryHessianElectricContraction h u y i) x i)=
      dot3 div e+matrixSq B := by
  intro B e D
  let V := actualRecoveryGradient h u
  let J := actualRecoveryCovariantHessian h u
  have vd (a : Ix3) : DifferentiableAt ℝ (fun y=>V y a) x := by
    change DifferentiableAt ℝ (fun y=>∑ i,((h y)⁻¹) a i*normCutSpatialPartial u y i) x
    exact (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun i _=>
      (((actual_native_spin_inverse_h_smooth Ω h H S P a i).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul
        (actual_normCutSpatialPartial_of_C2 u x
          ((U.contDiffAt (O.mem_nhds hx)).of_le (by simp)) i).hasFDerivAt)).differentiableAt
  have jd (i a : Ix3) : DifferentiableAt ℝ (fun y=>J y i a) x :=
    ((actual_native_covariant_hessian_is_smoothOn_same_chart Ω O h u H U S P i a).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have vr (a : Ix3) : V x a=e a := by
    have I : (1:SpinRealMatrix)⁻¹=1 := by
      simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    change ((h x)⁻¹).mulVec e a=e a
    rw [h1,I,Matrix.one_mulVec]
  have B' := actual_original_covariant_hessian_same_normal h u x h0
  have dv (i a : Ix3) : normCutSpatialPartial (fun y=>V y a) x i=B i a :=
    (actual_original_h_raised_gradient_normal_first_jet Ω O h u H U S P x hx h1 h0 i a).trans
      (congrFun (congrFun B'.symm i) a)
  have T (i : Ix3) : normCutSpatialPartial (fun y=>actualRecoveryHessianElectricContraction h u y i) x i=
      (∑ a : Ix3,normCutSpatialPartial (fun y=>J y i a) x i*e a)+∑ a : Ix3,B i a*B i a := by
    change normCutSpatialPartial (fun y=>∑ a : Ix3,J y i a*V y a) x i=_
    calc
      _=∑ a : Ix3,normCutSpatialPartial (fun y=>J y i a*V y a) x i :=
        actual_partial_fun_sum (fun a y=>J y i a*V y a) x i
          (fun a=>show DifferentiableAt ℝ (fun y=>J y i a*V y a) x from (jd i a).mul (vd a))
      _=_ := by
        have ee (a : Ix3) : normCutSpatialPartial (fun y=>J y i a*V y a) x i=
            normCutSpatialPartial (fun y=>J y i a) x i*e a+B i a*B i a := by
          rw [actual_written_partial_mul _ _ x i (jd i a) (vd a),vr,dv]
        simp_rw [ee,Finset.sum_add_distrib]
  simp_rw [T]
  rw [Finset.sum_add_distrib]
  change _=dot3 D e+∑ i : Ix3,∑ a : Ix3,B i a*B i a
  congr 1
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul]
  change (∑ a : Ix3,D a*e a)=dot3 D e
  rw [Fin.sum_univ_three]
  rfl

theorem actual_native_normal_rotating_same_field_Bochner_Hessian_zero
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (flat : ∀ i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j x=0)
    (C : ∀ y∈Ω,actualRecoveryDensityLaplace h u y=0)
    (w : ℝ) (W : EqOn (actualRecoveryElectricNormSquared h u) (fun _=>w) Ω) :
    actualRecoveryCovariantHessian h u x=0 := by
  let B := actualRecoveryCovariantHessian h u
  let e := actualRecoveryLogDifferentialAxis u x
  let V := actualRecoveryHessianElectricContraction h u
  let D := fun a=>∑ i : Ix3,normCutSpatialPartial (fun y=>B y i a) x i
  let p := ∑ i : Ix3,normCutSpatialPartial (fun y=>V y i) x i
  have A := actual_recovery_true_constant_electric_length_annihilates_Hessian_vector Ω O h u H U S P w W
  have V0 (i : Ix3) : (fun y=>V y i)=ᶠ[𝓝 x](fun _=>0) :=
    (O.eventually_mem hx).mono fun y hy=>A y hy i
  have p0 : p=0 := by
    change (∑ i : Ix3,_) =0
    have f (i : Ix3) : normCutSpatialPartial (fun y=>V y i) x i=0 := by
      unfold normCutSpatialPartial
      rw [(V0 i).fderiv_eq]
      simp
    simp only [f,Finset.sum_const_zero]
  have G : actualRecoveryGradient h u x=e := by
    have I : (1:SpinRealMatrix)⁻¹=1 := by
      simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    change ((h x)⁻¹).mulVec e=e
    rw [h1,I,Matrix.one_mulVec]
  have Be : matrixAt (B x) e=0 := by
    funext i
    have F : matrixAt (B x) e i=V x i := by
      change (∑ a : Ix3,B x i a*e a)=∑ a : Ix3,B x i a*actualRecoveryGradient h u x a
      rw [G]
    exact F.trans (A x hx i)
  have B' := actual_original_covariant_hessian_same_normal h u x h0
  have BS (a b : Ix3) : B x a b=B x b a := by
    change actualRecoveryCovariantHessian h u x a b=actualRecoveryCovariantHessian h u x b a
    rw [B']
    exact actual_scalarChartPartial_second_symm u x ((U.contDiffAt (O.mem_nhds hx)).of_le (by simp)) a b
  have Rec (a b : Ix3) : spatialNativeRicci h x a b=lineRicci (B x) e b a := by
    rw [actual_native_ricci_normal_same_flat_and_Maxwell Ω O h u H U S P x hx h1 h0 flat (C x hx) a b]
    have E : actualRecoveryHessianAxes u x a b=B x b a :=
      (congrFun (congrFun B'.symm a) b).trans (BS a b)
    change actualRecoveryHessianAxes u x a b-e a*e b+sq3 e*h x a b=
      B x b a-e b*e a+(if b=a then sq3 e else 0)
    rw [E,h1,Matrix.one_apply]
    by_cases ab : a=b
    · subst b
      simp
    · simp [ab,Ne.symm ab,mul_comm]
  have Dc : D=matrixAt (lineRicci (B x) e) e := by
    funext j
    have R := actual_native_normal_original_Hessian_divergence_reads_same_Ricci Ω O h u H U S P x hx h1 h0 C j
    change D j=∑ a : Ix3,spatialNativeRicci h x a j*e a at R
    rw [R]
    simp only [Rec,matrixAt]
  have Prod : p=dot3 D e+matrixSq (B x) :=
    actual_native_normal_product_Hessian_gradient_divergence Ω O h u H U S P x hx h1 h0
  exact rotating_source_Hessian_zero (B x) e D p Be Dc p0 Prod

#print axioms actual_native_normal_original_Hessian_divergence_reads_same_Ricci
#print axioms actual_native_normal_product_Hessian_gradient_divergence
#print axioms actual_native_normal_rotating_same_field_Bochner_Hessian_zero
end
end EMClassification.Tod3.Recovery