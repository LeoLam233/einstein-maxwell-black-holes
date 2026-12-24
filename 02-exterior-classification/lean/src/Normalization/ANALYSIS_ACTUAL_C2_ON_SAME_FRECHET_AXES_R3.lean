import TOD2_NORM_ANALYSIS_ACTUAL_EUCLIDEAN_FINITE_AXIS_DERIVATIVE_R4
import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_LOCAL_RIGHT_INVERSE_R7

/-! Finite scalar-axis readback of *actual* Fréchet differentiability.
For the moving Newton tail the Fréchet existence is proved under
the integral; the scalar Hessian and its continuity are read from
the same kernel, and are not used as a replacement for existence. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_axis_covector_contDiffOn
    (O:Set SpaceModel) (n:WithTop ENat) (g:Ix3→SpaceModel→ℝ)
    (G:∀i,ContDiffOn ℝ n (g i) O) :
    ContDiffOn ℝ n (fun x=>normActualAxisCovector (fun i=>g i x)) O := by
  unfold normActualAxisCovector
  exact ContDiffOn.sum (fun i _=>(G i).smul contDiffOn_const)

theorem norm_actual_C2On_from_own_axis_and_frechet_derivatives
    (O:Set SpaceModel) (o:IsOpen O) (u:SpaceModel→ℝ)
    (D:∀x∈O,DifferentiableAt ℝ u x)
    (d:Ix3→SpaceModel→ℝ) (M:∀i,EqOn (normActualScalarAxisDir i u) (d i) O)
    (DD:∀i:Ix3,∀x∈O,DifferentiableAt ℝ (d i) x)
    (H:Ix3→Ix3→SpaceModel→ℝ)
    (N:∀i j,EqOn (normActualScalarAxisDir j (d i)) (H i j) O)
    (HC:∀i j,ContinuousOn (H i j) O) :
    ContDiffOn ℝ 2 u O := by
  have cov (v:SpaceModel→ℝ) (Dv:∀x∈O,DifferentiableAt ℝ v x) (g:Ix3→SpaceModel→ℝ)
      (G:∀i,EqOn (normActualScalarAxisDir i v) (g i) O) :
      EqOn (fderivWithin ℝ v O) (fun x=>normActualAxisCovector (fun i=>g i x)) O := by
    intro x hx
    rw [fderivWithin_eq_fderiv (o.uniqueDiffOn x hx) (Dv x hx)]
    have E (i:Ix3) : fderiv ℝ v x (endUnitAxis i)=g i x :=
      (norm_actual_scalar_axis_reads_same_fderiv v x i (Dv x hx)).symm.trans (G i hx)
    change fderiv ℝ v x=normActualAxisCovector (fun i=>g i x)
    rw [←show (fun i=>fderiv ℝ v x (endUnitAxis i))=(fun i=>g i x) from funext E]
    exact (norm_actual_axis_covector_reads_same_CLM _).symm
  have dC (i:Ix3) : ContDiffOn ℝ 1 (d i) O := by
    rw [show (1:WithTop ENat)=0+1 by norm_num,contDiffOn_succ_iff_fderivWithin o.uniqueDiffOn]
    refine ⟨fun x hx=>(DD i x hx).differentiableWithinAt,by simp,?_⟩
    exact (norm_actual_axis_covector_contDiffOn O 0 (H i)
      (fun j=>contDiffOn_zero.mpr (HC i j))).congr (cov (d i) (DD i) (H i) (N i))
  rw [show (2:WithTop ENat)=1+1 by norm_num,contDiffOn_succ_iff_fderivWithin o.uniqueDiffOn]
  exact ⟨fun x hx=>(D x hx).differentiableWithinAt,by simp,
    (norm_actual_axis_covector_contDiffOn O 1 d dC).congr (cov u D d M)⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_C2On_from_own_axis_and_frechet_derivatives
