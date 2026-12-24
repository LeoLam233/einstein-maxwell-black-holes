import integration_tod3.RecoveryActualRotationFlatKillingGerm

/-! The original genuine shift one-form λ becomes e^{2u}λ.
Its symmetric covariant derivative contains exactly the
additional contraction X(u); its half exterior differential
contains precisely du∧λ. All are actual first derivatives. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

def actualRecoveryConformalCovector (u : SpaceModel→ℝ) (p : SpaceModel→Tangent)
    (x : SpaceModel) : Tangent :=
  Real.exp (2*u x) • p x

def actualRecoveryCovectorWedge (p q : Tangent) : SpinRealMatrix :=
  fun i j=>p i*q j-p j*q i

theorem actual_recovery_conformal_exp2_original_partial
    (u : SpaceModel→ℝ) (x : SpaceModel) (U : DifferentiableAt ℝ u x) (i : Ix3) :
    normCutSpatialPartial (fun y=>Real.exp (2*u y)) x i=
      2*Real.exp (2*u x)*actualRecoveryLogDifferentialAxis u x i := by
  have D := (Real.hasDerivAt_exp (2*u x)).comp_hasFDerivAt x (U.hasFDerivAt.const_mul (2:ℝ))
  have E := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) D.fderiv
  change normCutSpatialPartial (fun y=>Real.exp (2*u y)) x i=_ at E
  rw [E]
  simp only [_root_.smul_apply,smul_eq_mul]
  change Real.exp (2*u x)*(2*actualRecoveryLogDifferentialAxis u x i)=_
  ring

theorem actual_recovery_conformal_half_rotation_same_covector
    (u : SpaceModel→ℝ) (p : SpaceModel→Tangent) (x : SpaceModel)
    (U : DifferentiableAt ℝ u x) (P : ∀ a,DifferentiableAt ℝ (fun y=>p y a) x) :
    actualRecoveryRotationHalfExterior (actualRecoveryConformalCovector u p) x=
      Real.exp (2*u x) • (actualRecoveryRotationHalfExterior p x+
        actualRecoveryCovectorWedge (actualRecoveryLogDifferentialAxis u x) (p x)) := by
  ext i j
  let a := fun y=>Real.exp (2*u y)
  let E := actualRecoveryLogDifferentialAxis u x
  have Ad : DifferentiableAt ℝ a x := ((U.const_mul (2:ℝ)).exp)
  have d (i j : Ix3) :
      normCutSpatialPartial (fun y=>actualRecoveryConformalCovector u p y j) x i=
        2*a x*E i*p x j+a x*normCutSpatialPartial (fun y=>p y j) x i := by
    change normCutSpatialPartial (fun y=>a y*p y j) x i=_
    rw [actual_written_partial_mul a (fun y=>p y j) x i Ad (P j)]
    exact congrArg (fun v=>v*p x j+a x*normCutSpatialPartial (fun y=>p y j) x i)
      (actual_recovery_conformal_exp2_original_partial u x U i)
  change (1/2:ℝ)*(normCutSpatialPartial (fun y=>actualRecoveryConformalCovector u p y j) x i-
    normCutSpatialPartial (fun y=>actualRecoveryConformalCovector u p y i) x j)=
      a x*((1/2:ℝ)*(normCutSpatialPartial (fun y=>p y j) x i-
        normCutSpatialPartial (fun y=>p y i) x j)+(E i*p x j-E j*p x i))
  rw [d,d]
  ring

theorem actual_recovery_conformal_covector_jet_same_slots
    (h : SpatialCov2) (u : SpaceModel→ℝ) (p : SpaceModel→Tangent) (x : SpaceModel)
    (U : DifferentiableAt ℝ u x) (P : ∀ a,DifferentiableAt ℝ (fun y=>p y a) x)
    (Hd : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x)
    (S : ∀ a b,h x a b=h x b a)
    (H : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) (i j : Ix3) :
    let E := actualRecoveryLogDifferentialAxis u x
    let v := ((h x)⁻¹).mulVec E
    actualRecoveryCovectorJet (actualRecoveryMetric h u) (actualRecoveryConformalCovector u p) x i j=
      Real.exp (2*u x)*(actualRecoveryCovectorJet h p x i j+
        E i*p x j-E j*p x i+(∑ k : Ix3,v k*p x k)*h x i j) := by
  intro E v
  let a := fun y=>Real.exp (2*u y)
  let q := actualRecoveryConformalCovector u p
  let g := actualRecoveryMetric h u
  let Γ := actualNativeSpinGamma h i x
  have Ad : DifferentiableAt ℝ a x := (U.const_mul (2:ℝ)).exp
  have d : normCutSpatialPartial (fun y=>q y j) x i=
      2*a x*E i*p x j+a x*normCutSpatialPartial (fun y=>p y j) x i := by
    change normCutSpatialPartial (fun y=>a y*p y j) x i=_
    rw [actual_written_partial_mul a (fun y=>p y j) x i Ad (P j)]
    exact congrArg (fun w=>w*p x j+a x*normCutSpatialPartial (fun y=>p y j) x i)
      (actual_recovery_conformal_exp2_original_partial u x U i)
  have B (k : Ix3) : actualNativeSpinGamma g i x k j=
      Γ k j+E i*(1:SpinRealMatrix) k j+E j*(1:SpinRealMatrix) k i-v k*h x i j := by
    have T := congrFun (congrFun (actual_conformal_real_Gamma_difference h u x U Hd S H i) k) j
    change actualNativeSpinGamma g i x k j=_
    change actualNativeSpinGamma g i x k j=
      Γ k j+(E i*(1:SpinRealMatrix) k j+E j*(1:SpinRealMatrix) k i-v k*h x i j) at T
    rw [T]
    ring
  change normCutSpatialPartial (fun y=>q y j) x i-
    (∑ k : Ix3,actualNativeSpinGamma g i x k j*(a x*p x k))=
      a x*((normCutSpatialPartial (fun y=>p y j) x i-∑ k : Ix3,Γ k j*p x k)+
        E i*p x j-E j*p x i+(∑ k : Ix3,v k*p x k)*h x i j)
  rw [d]
  simp_rw [B,Matrix.one_apply]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2] <;> ring

theorem actual_recovery_conformal_shift_covector_keeps_same_Killing_condition
    (h : SpatialCov2) (u : SpaceModel→ℝ) (p : SpaceModel→Tangent) (x : SpaceModel)
    (U : DifferentiableAt ℝ u x) (P : ∀ a,DifferentiableAt ℝ (fun y=>p y a) x)
    (Hd : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x)
    (S : ∀ a b,h x a b=h x b a)
    (H : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (K : actualRecoveryCovectorJet h p x+(actualRecoveryCovectorJet h p x).transpose=0)
    (Tang : ∑ k : Ix3,actualRecoveryGradient h u x k*p x k=0) :
    let g := actualRecoveryMetric h u
    let q := actualRecoveryConformalCovector u p
    actualRecoveryCovectorJet g q x+(actualRecoveryCovectorJet g q x).transpose=0 := by
  intro g q
  ext i j
  change actualRecoveryCovectorJet g q x i j+actualRecoveryCovectorJet g q x j i=0
  have K' : actualRecoveryCovectorJet h p x i j+actualRecoveryCovectorJet h p x j i=0 :=
    congrFun (congrFun K i) j
  have R (i j : Ix3) :
      actualRecoveryCovectorJet g q x i j=
        Real.exp (2*u x)*(actualRecoveryCovectorJet h p x i j+
          actualRecoveryLogDifferentialAxis u x i*p x j-
          actualRecoveryLogDifferentialAxis u x j*p x i) := by
    rw [actual_recovery_conformal_covector_jet_same_slots h u p x U P Hd S H i j]
    change Real.exp (2*u x)*(actualRecoveryCovectorJet h p x i j+
      actualRecoveryLogDifferentialAxis u x i*p x j-
      actualRecoveryLogDifferentialAxis u x j*p x i+
      (∑ k : Ix3,actualRecoveryGradient h u x k*p x k)*h x i j)=_
    rw [Tang,zero_mul,add_zero]
  rw [R,R]
  linear_combination Real.exp (2*u x)*K'

#print axioms actual_recovery_conformal_exp2_original_partial
#print axioms actual_recovery_conformal_half_rotation_same_covector
#print axioms actual_recovery_conformal_covector_jet_same_slots
#print axioms actual_recovery_conformal_shift_covector_keeps_same_Killing_condition
end
end EMClassification.Tod3.Recovery