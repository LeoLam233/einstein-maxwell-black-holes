import integration_tod3.RecoveryActualRotationElectricLengthBridge
import integration_tod3.RecoveryActualRotationNormLocallyConstant
import integration_tod3.RecoveryActualConformalUnitSpinFromSameLimit
import integration_tod3.RecoveryActualRotatingSameElectricHessianZero

/-! The nonzero-rotation case now uses the one retained
physical spinor to obtain local constancy of the actual
electric length. The same normal-chart Maxwell and Bochner
identities then force the Hessian, not a substitute Hessian. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

theorem actual_recovery_same_g_inverse_pair_reads_true_frame
    (h : SpinRealMatrix) (e p : Tangent)
    (S : ∀ a b,h a b=h b a) (P : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    let J := actualSpinFrame h
    dot3 (J.transpose.mulVec e) (J.transpose.mulVec p)=∑ k : Ix3,h⁻¹.mulVec e k*p k := by
  intro J
  have E : h⁻¹=J*J.transpose := actual_native_spin_h_inverse_same_frame h S P
  rw [E,←Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,dot3]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

theorem actual_recovery_lowered_true_shift_raised_du_pair
    (h : SpinRealMatrix) (e X : Tangent)
    (S : ∀ a b,h a b=h b a) (P : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic h v) :
    ∑ k : Ix3,h⁻¹.mulVec e k*h.mulVec X k=dot3 e X := by
  let E := h⁻¹.mulVec e
  have K : h.mulVec E=e := by
    unfold E
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit h S P),
      Matrix.one_mulVec]
  change ∑ k : Ix3,E k*h.mulVec X k=dot3 e X
  rw [←K]
  simp only [Matrix.mulVec,dotProduct,dot3]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero,S 1 0,S 2 0,S 2 1]
  ring

theorem actual_recovery_same_rotating_fields_force_same_electric_locally_constant
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u b : SpaceModel→ℝ)
    (q : SpaceModel→Tangent) (z : SpaceModel→Spin)
    (H : ∀ a c,ContDiffOn ℝ ∞ (fun y=>h y a c) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a c,h y a c=h y c a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (qs : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) Ω)
    (zs : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (z0 : ∀ y∈Ω,0<sqSpin (z y))
    (parallel : ∀ y∈Ω,∀ i,actualNativeSpinImprovedCov h u i z y=0)
    (K : ∀ y∈Ω,actualRecoveryCovectorJet h q y+(actualRecoveryCovectorJet h q y).transpose=0)
    (Tang : ∀ y∈Ω,∑ k : Ix3,actualRecoveryGradient h u y k*q y k=0)
    (field : ∀ y∈Ω,let J := actualSpinFrame (h y)
      let E := J.transpose.mulVec (actualRecoveryLogDifferentialAxis u y)
      J.transpose*actualRecoveryRotationHalfExterior q y*J=
        b y • (horizontalCurvatureMatrix E : SpinRealMatrix))
    (C₀ : ℝ) (C₀0 : C₀≠0)
    (C : ∀ y∈Ω,(b y)^2+sq3 ((actualSpinFrame (h y)).transpose.mulVec (q y))=C₀)
    (x : SpaceModel) (hx : x∈Ω) :
    ∃ w : ℝ,actualRecoveryElectricNormSquared h u=ᶠ[𝓝 x](fun _=>w) := by
  let g := actualRecoveryMetric h u
  let Q := actualRecoveryConformalCovector u q
  let a := actualNativeNormalizeSpinor (actualNativeSpinHalfConformal u z)
  obtain ⟨az,ap⟩ :=
    actual_recovery_unit_parallel_conformal_spin_from_same_original_limit Ω O h u z H U S P zs z0 parallel
  have gs (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>g y i j) Ω := by
    change ContDiffOn ℝ ∞ (fun y=>(Real.exp (u y))^2*h y i j) Ω
    exact ((Real.contDiff_exp.comp_contDiffOn U).pow 2).mul (H i j)
  have gg (y : SpaceModel) (hy : y∈Ω) (i j : Ix3) : g y i j=g y j i := by
    change (Real.exp (u y))^2*h y i j=(Real.exp (u y))^2*h y j i
    rw [S y hy i j]
  have gp (y : SpaceModel) (hy : y∈Ω) : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (g y) v :=
    actual_native_spin_conformal_metric_positive (h y) (Real.exp (u y)) (Real.exp_pos _) (P y hy)
  have qS (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Q y i) Ω := by
    change ContDiffOn ℝ ∞ (fun y=>Real.exp (2*u y)*q y i) Ω
    exact (Real.contDiff_exp.comp_contDiffOn ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(2:ℝ)) Ω).mul U)).mul (qs i)
  have ud (y : SpaceModel) (hy : y∈Ω) : DifferentiableAt ℝ u y :=
    (U.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  have qd (y : SpaceModel) (hy : y∈Ω) (a : Ix3) : DifferentiableAt ℝ (fun w=>q w a) y :=
    ((qs a).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)
  have Qk (y : SpaceModel) (hy : y∈Ω) :
      actualRecoveryCovectorJet g Q y+(actualRecoveryCovectorJet g Q y).transpose=0 :=
    actual_recovery_conformal_shift_covector_keeps_same_Killing_condition h u q y
      (ud y hy) (qd y hy)
      (fun a b=>((H a b).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp))
      (S y hy) (P y hy) (K y hy) (Tang y hy)
  obtain ⟨r,R⟩ := actual_recovery_same_Killing_rotation_norm_locally_constant Ω O g a Q gs gg gp az
    (fun y hy=>(ap y hy).1) (fun y hy=>(ap y hy).2) qS Qk x hx
  refine ⟨r/C₀,?_⟩
  filter_upwards [R,O.eventually_mem hx] with y hy hyΩ
  have tr : dot3 ((actualSpinFrame (h y)).transpose.mulVec (actualRecoveryLogDifferentialAxis u y))
      ((actualSpinFrame (h y)).transpose.mulVec (q y))=0 :=
    (actual_recovery_same_g_inverse_pair_reads_true_frame (h y)
      (actualRecoveryLogDifferentialAxis u y) (q y) (S y hyΩ) (P y hyΩ)).trans (Tang y hyΩ)
  have E := actual_recovery_conformal_rotation_norm_is_same_electric_length h u q y
    (b y) C₀ (ud y hyΩ) (qd y hyΩ) (S y hyΩ) (P y hyΩ) (field y hyΩ) (C y hyΩ) tr
  change actualRecoveryTwoFormNormSquared (g y) (actualRecoveryRotationHalfExterior Q y)=r at hy
  change actualRecoveryElectricNormSquared h u y=r/C₀
  apply (eq_div_iff C₀0).2
  rw [mul_comm,←E]
  exact hy

#print axioms actual_recovery_same_g_inverse_pair_reads_true_frame
#print axioms actual_recovery_lowered_true_shift_raised_du_pair
#print axioms actual_recovery_same_rotating_fields_force_same_electric_locally_constant
end
end EMClassification.Tod3.Recovery