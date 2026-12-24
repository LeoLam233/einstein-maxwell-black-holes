import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_HARMONIC_FAR_JETS_R5
import integration_tod3.RecoveryActualGreenKernelNative

/-! The very same finite MP Cartesian potential is harmonic off
its original centres in the actual derivatives of the sphere flux. -/
namespace EMClassification.MPCenters
open Set Filter Function Tod3.Recovery
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1390000
variable {k:ℕ}

theorem mp_actual_real_finite_pole_Euclidean_potential_is_same_harmonic
    (P:MPCenters k) :
    let p:=P.mpActualEuclideanCenter
    let V:=P.mpActualSameEuclideanHarmonicDeviation
    ContDiffOn ℝ ∞ V ((range p)ᶜ)∧
      ∀x∉range p,actualMPWrittenLaplacian V x=0 := by
  intro p V
  let U:Set SpaceModel:=(range p)ᶜ
  have Uo : IsOpen U:=(finite_range p).isClosed.isOpen_compl
  let K:=fun i:Fin k=>actualMPGreenKernel (p i)
  let v:=fun i:Fin k=>fun x=>P.mass i*K i x
  have sv (x:SpaceModel) (X:x∈U) (i:Fin k) :
      ContDiffAt ℝ ∞ (K i) x:=
    actual_MP_kernel_local_contDiff (p i) x (fun e=>X ⟨i,e.symm⟩)
  have vS (x:SpaceModel) (X:x∈U) (i:Fin k) :
      ContDiffAt ℝ ∞ (v i) x:=contDiffAt_const.mul (sv x X i)
  have vCs : ContDiffOn ℝ ∞ V U:=by
    intro x X
    exact (ContDiffAt.sum (s:=Finset.univ) (fun i _=>vS x X i)).contDiffWithinAt
  refine ⟨vCs,?_⟩
  intro x X
  have XU:x∈U:=X
  have P₀ (y:SpaceModel) (Y:y∈U) (i:Ix3) :
      normCutSpatialPartial V y i=∑j:Fin k,P.mass j*normCutSpatialPartial (K j) y i := by
    have J : HasFDerivAt V (∑j:Fin k,P.mass j • fderiv ℝ (K j) y) y := by
      have A (j:Fin k):HasFDerivAt (v j) (P.mass j • fderiv ℝ (K j) y) y :=
        ((sv y Y j).differentiableAt (by simp)).hasFDerivAt.const_mul _
      exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>A j)
    unfold normCutSpatialPartial
    rw [J.fderiv]
    simp only [sum_apply,smul_apply,smul_eq_mul]
  have P₁ (i:Ix3) :
      normCutSpatialPartial (fun y=>normCutSpatialPartial V y i) x i=
        ∑j:Fin k,P.mass j*normCutSpatialPartial (fun y=>normCutSpatialPartial (K j) y i) x i := by
    have E : (fun y=>normCutSpatialPartial V y i)=ᶠ[𝓝 x]
        (fun y=>∑j:Fin k,P.mass j*normCutSpatialPartial (K j) y i):=
      (Uo.eventually_mem XU).mono (fun y Y=>P₀ y Y i)
    have S (j:Fin k) : DifferentiableAt ℝ (fun y=>normCutSpatialPartial (K j) y i) x := by
      exact (((sv x XU j).fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have J : HasFDerivAt (fun y=>∑j:Fin k,P.mass j*normCutSpatialPartial (K j) y i)
        (∑j:Fin k,P.mass j • fderiv ℝ (fun y=>normCutSpatialPartial (K j) y i) x) x :=
      HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(S j).hasFDerivAt.const_mul _)
    change (fderiv ℝ (fun y=>normCutSpatialPartial V y i) x) (endUnitAxis i)=_
    rw [E.fderiv_eq,J.fderiv]
    simp only [sum_apply,smul_apply,smul_eq_mul]
    rfl
  unfold actualMPWrittenLaplacian
  simp_rw [P₁]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun j _=>?_ )
  rw [←Finset.mul_sum]
  have H : actualMPWrittenLaplacian (K j) x=0:=
    actual_MP_kernel_is_native_harmonic_off_center (p j) x (fun e=>X ⟨j,e.symm⟩)
  exact mul_eq_zero_of_right _ H

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_real_finite_pole_Euclidean_potential_is_same_harmonic
