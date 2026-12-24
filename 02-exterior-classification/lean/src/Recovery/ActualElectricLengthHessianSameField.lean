import integration_tod3.RecoveryActualLocalHessianHarmonicTrace

/-! The true h-norm of the actual electric one-form controls
its same Hessian contraction on every physical chart. In
the rotating branch this defines precisely P(grad u,·). -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000

def actualRecoveryElectricNormSquared (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ a : Ix3,∑ b : Ix3,((h x)⁻¹) a b*
    (actualRecoveryLogDifferentialAxis u x a*actualRecoveryLogDifferentialAxis u x b)

def actualRecoveryHessianElectricContraction (h : SpatialCov2) (u : SpaceModel→ℝ)
    (x : SpaceModel) (i : Ix3) : ℝ :=
  ∑ a : Ix3,actualRecoveryCovariantHessian h u x i a*actualRecoveryGradient h u x a

theorem actual_recovery_same_electric_norm_derivative_is_Hessian_contraction
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (i : Ix3) :
    normCutSpatialPartial (actualRecoveryElectricNormSquared h u) x i=
      2*actualRecoveryHessianElectricContraction h u x i := by
  let K := fun y=>(h y)⁻¹
  let f (a : Ix3) := fun y=>actualRecoveryLogDifferentialAxis u y a
  let p (a b : Ix3) := fun y=>K y a b*(f a y*f b y)
  let A := actualNativeSpinGamma h i x
  have kd (a b : Ix3) : DifferentiableAt ℝ (fun y=>K y a b) x :=
    ((actual_native_spin_inverse_h_smooth Ω h H S P a b).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have fd (a : Ix3) : DifferentiableAt ℝ (f a) x :=
    ((actual_normCutSpatialPartial_smoothCoefficients u Ω O U a).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have pd (a b : Ix3) : DifferentiableAt ℝ (p a b) x := (kd a b).mul ((fd a).mul (fd b))
  have sd (a : Ix3) : DifferentiableAt ℝ (fun y=>∑ b,p a b y) x :=
    (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun b _=>(pd a b).hasFDerivAt)).differentiableAt
  change normCutSpatialPartial (fun y=>∑ a : Ix3,∑ b : Ix3,p a b y) x i=_
  rw [actual_partial_fun_sum (fun a y=>∑ b,p a b y) x i sd]
  simp_rw [actual_partial_fun_sum (p _) x i (pd _)]
  have J (a b : Ix3) : normCutSpatialPartial (fun y=>K y a b) x i=
      -(A*K x) a b-(K x*A.transpose) a b :=
    congrArg (fun C : SpinRealMatrix=>C a b)
      (actual_native_local_inverse_metric_compatibility Ω O h H S P x hx i)
  have pp (a b : Ix3) : normCutSpatialPartial (p a b) x i=
      (-(A*K x) a b-(K x*A.transpose) a b)*(f a x*f b x)+
        K x a b*(normCutSpatialPartial (f a) x i*f b x+f a x*normCutSpatialPartial (f b) x i) := by
    change normCutSpatialPartial (fun y=>K y a b*(f a y*f b y)) x i=_
    rw [actual_written_partial_mul (fun y=>K y a b) (fun y=>f a y*f b y) x i (kd a b)
        (show DifferentiableAt ℝ (fun y=>f a y*f b y) x from (fd a).mul (fd b)),
      actual_written_partial_mul (f a) (f b) x i (fd a) (fd b),J]
  have Ks : (K x).transpose=K x := by
    change ((h x)⁻¹).transpose=(h x)⁻¹
    rw [Matrix.transpose_nonsing_inv,show (h x).transpose=h x from Matrix.ext (fun a b=>S x hx b a)]
  have sy (a b : Ix3) : K x a b=K x b a := congrFun (congrFun Ks b) a
  simp_rw [pp]
  change _=2*∑ a : Ix3,(normCutSpatialPartial (f a) x i-
    ∑ b : Ix3,A b a*f b x)*(∑ b : Ix3,K x a b*f b x)
  simp_rw [Matrix.mul_apply,Matrix.transpose_apply]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero,sy 1 0,sy 2 0,sy 2 1]
  ring

theorem actual_recovery_true_constant_electric_length_annihilates_Hessian_vector
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (w : ℝ) (C : EqOn (actualRecoveryElectricNormSquared h u) (fun _=>w) Ω) :
    ∀ x∈Ω,∀ i,actualRecoveryHessianElectricContraction h u x i=0 := by
  intro x hx i
  have E : actualRecoveryElectricNormSquared h u=ᶠ[𝓝 x](fun _=>w) :=
    (O.eventually_mem hx).mono fun y hy=>C hy
  have D : normCutSpatialPartial (actualRecoveryElectricNormSquared h u) x i=0 := by
    unfold normCutSpatialPartial
    rw [E.fderiv_eq]
    simp
  rw [actual_recovery_same_electric_norm_derivative_is_Hessian_contraction Ω O h u H U S P x hx i] at D
  linarith only [D]

#print axioms actual_recovery_same_electric_norm_derivative_is_Hessian_contraction
#print axioms actual_recovery_true_constant_electric_length_annihilates_Hessian_vector
end
end EMClassification.Tod3.Recovery