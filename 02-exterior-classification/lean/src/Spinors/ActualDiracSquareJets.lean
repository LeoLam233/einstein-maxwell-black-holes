import integration_tod3.SpinActualDivergenceCutoff
import integration_tod3.SpinActualDiracScalarPrincipal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Genuine chart differentiation of the two-component Dirac
operator used on smooth tests. Its second-order part is read
from the same chart Hessian, including mixed symmetry. Every
other term is explicitly at order ≤ 1 in the tested spinor. -/
namespace EMClassification.Tod3.SpinClifford
open SpinWeak SpinCompactness
open scoped ContDiff BigOperators
noncomputable section

abbrev SpinMat := Fin 2→Fin 2→ℂ

def complexDir (i : Fin 3) (z : CubePoint→ℂ) (x : CubePoint) : ℂ :=
  fderiv ℝ z x (cubeCoordinate i)

def writtenSpinPartial (i : Fin 3) (z : CubePoint→Spin) (x : CubePoint) : Spin :=
  fun a=>complexDir i (fun y=>z y a) x

def spinMatrixApply (M : SpinMat) (z : Spin) : Spin :=
  fun a=>∑ b,M a b*z b

theorem complexDir_smooth (f : CubePoint→ℂ) (F : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (complexDir i f) :=
  (F.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem complexDir_add (i : Fin 3) {p q : CubePoint→ℂ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : CubePoint) :
    complexDir i (fun y=>p y+q y) x=complexDir i p x+complexDir i q x := by
  change fderiv ℝ (p+q) x (cubeCoordinate i)=_
  rw [fderiv_add (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  rfl

theorem complexDir_mul (i : Fin 3) {p q : CubePoint→ℂ}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (x : CubePoint) :
    complexDir i (fun y=>p y*q y) x=complexDir i p x*q x+p x*complexDir i q x := by
  change fderiv ℝ (p*q) x (cubeCoordinate i)=_
  rw [fderiv_mul (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul,complexDir]
  ring

theorem complex_sum_smooth {α : Type*} (T : Finset α) (f : α→CubePoint→ℂ)
    (h : ∀ j∈T,ContDiff ℝ ∞ (f j)) :
    ContDiff ℝ ∞ (fun x=>∑ j∈T,f j x) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact contDiff_const
  | @insert j T hj IH =>
      simpa only [Finset.sum_insert hj] using
        (h j (Finset.mem_insert_self j T)).add (IH (fun k hk=>h k (Finset.mem_insert_of_mem hk)))

theorem complexDir_sum {α : Type*} (T : Finset α) (f : α→CubePoint→ℂ)
    (h : ∀ j∈T,ContDiff ℝ ∞ (f j)) (i : Fin 3) (x : CubePoint) :
    complexDir i (fun y=>∑ j∈T,f j y) x=∑ j∈T,complexDir i (f j) x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty,complexDir]
      rw [(hasFDerivAt_const (0:ℂ) x).fderiv]
      rfl
  | @insert j T hj IH =>
      have R (k : α) (hk : k∈T) := h k (Finset.mem_insert_of_mem hk)
      simp only [Finset.sum_insert hj]
      rw [complexDir_add i (h j (Finset.mem_insert_self j T)) (complex_sum_smooth T f R),IH R]

theorem written_spin_mixed_symm (z : CubePoint→ℂ) (x : CubePoint)
    (h : ContDiffAt ℝ 2 z x) (i j : Fin 3) :
    complexDir i (complexDir j z) x=complexDir j (complexDir i z) x := by
  let H := fderiv ℝ (fderiv ℝ z) x
  have C := (h.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have R (s t : Fin 3) : complexDir s (complexDir t z) x=H (cubeCoordinate s) (cubeCoordinate t) := by
    let K : (CubePoint→L[ℝ] ℂ)→L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (cubeCoordinate t)
    have D := K.hasFDerivAt.comp x C.hasFDerivAt
    change HasFDerivAt (fun y=>K (fderiv ℝ z y)) _ x at D
    change fderiv ℝ (fun y=>K (fderiv ℝ z y)) x (cubeCoordinate s)=_
    rw [D.fderiv]
    rfl
  rw [R,R]
  exact (h.isSymmSndFDerivAt (by simp)) _ _

theorem spinMatrixApply_add (M : SpinMat) (z w : Spin) :
    spinMatrixApply M (z+w)=spinMatrixApply M z+spinMatrixApply M w := by
  funext a
  simp only [spinMatrixApply,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem spinMatrixApply_sum {α : Type*} (T : Finset α) (M : SpinMat) (z : α→Spin) :
    spinMatrixApply M (∑ j∈T,z j)=∑ j∈T,spinMatrixApply M (z j) := by
  funext a
  simp only [spinMatrixApply,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem spin_mat_smooth_apply (A : CubePoint→SpinMat) (z : CubePoint→Spin)
    (hA : ∀ a b,ContDiff ℝ ∞ (fun x=>A x a b))
    (hz : ∀ b,ContDiff ℝ ∞ (fun x=>z x b)) (a : Fin 2) :
    ContDiff ℝ ∞ (fun x=>spinMatrixApply (A x) (z x) a) :=
  complex_sum_smooth Finset.univ _ (fun b _=>(hA a b).mul (hz b))

theorem written_spin_partial_matrix_apply (A : CubePoint→SpinMat) (z : CubePoint→Spin)
    (hA : ∀ a b,ContDiff ℝ ∞ (fun x=>A x a b))
    (hz : ∀ b,ContDiff ℝ ∞ (fun x=>z x b)) (i : Fin 3) (x : CubePoint) :
    writtenSpinPartial i (fun y=>spinMatrixApply (A y) (z y)) x =
      spinMatrixApply (fun a b=>complexDir i (fun y=>A y a b) x) (z x)+
        spinMatrixApply (A x) (writtenSpinPartial i z x) := by
  funext a
  simp only [writtenSpinPartial,spinMatrixApply,Pi.add_apply]
  rw [complexDir_sum Finset.univ _ (fun b _=>(hA a b).mul (hz b))]
  have hw (b : Fin 2) := complexDir_mul i (hA a b) (hz b) x
  simp_rw [hw]
  rw [Finset.sum_add_distrib]

def writtenSpinDirac (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat)
    (z : CubePoint→Spin) (x : CubePoint) : Spin :=
  (∑ i,spinMatrixApply (A i x) (writtenSpinPartial i z x))+spinMatrixApply (B x) (z x)

def writtenSpinDiracLowerSquared (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat)
    (z : CubePoint→Spin) (x : CubePoint) : Spin :=
  (∑ i,spinMatrixApply (A i x) (
    (∑ j,spinMatrixApply (fun a b=>complexDir i (fun y=>A j y a b) x) (writtenSpinPartial j z x))+
    (spinMatrixApply (fun a b=>complexDir i (fun y=>B y a b) x) (z x)+
      spinMatrixApply (B x) (writtenSpinPartial i z x))))+
      spinMatrixApply (B x) (writtenSpinDirac A B z x)

set_option maxHeartbeats 1500000 in
theorem written_spin_dirac_square_actual_jet
    (A : Fin 3→CubePoint→SpinMat) (B : CubePoint→SpinMat) (z : CubePoint→Spin)
    (hA : ∀ i a b,ContDiff ℝ ∞ (fun y=>A i y a b))
    (hB : ∀ a b,ContDiff ℝ ∞ (fun y=>B y a b))
    (hz : ∀ b,ContDiff ℝ ∞ (fun y=>z y b))
    (x : CubePoint) :
    writtenSpinDirac A B (writtenSpinDirac A B z) x =
      (∑ i,∑ j,spinMatrixApply (A i x)
         (spinMatrixApply (A j x) (writtenSpinPartial i (writtenSpinPartial j z) x)))+
      writtenSpinDiracLowerSquared A B z x := by
  have H (j : Fin 3) (b : Fin 2) : ContDiff ℝ ∞ (fun y=>writtenSpinPartial j z y b) :=
    complexDir_smooth _ (hz b) j
  have W (i : Fin 3) :
      writtenSpinPartial i (writtenSpinDirac A B z) x =
        (∑ j,spinMatrixApply (A j x) (writtenSpinPartial i (writtenSpinPartial j z) x))+
          ((∑ j,spinMatrixApply (fun a b=>complexDir i (fun y=>A j y a b) x) (writtenSpinPartial j z x))+
          (spinMatrixApply (fun a b=>complexDir i (fun y=>B y a b) x) (z x)+
            spinMatrixApply (B x) (writtenSpinPartial i z x))) := by
    funext a
    change complexDir i (fun y=>(∑ j,spinMatrixApply (A j y) (writtenSpinPartial j z y) a)+
      spinMatrixApply (B y) (z y) a) x=_
    rw [complexDir_add i (complex_sum_smooth Finset.univ _ (fun j _=>spin_mat_smooth_apply _ _ (hA j) (H j) a))
      (spin_mat_smooth_apply _ _ hB hz a),complexDir_sum Finset.univ _
        (fun j _=>spin_mat_smooth_apply _ _ (hA j) (H j) a)]
    have H1 (j : Fin 3) := congrFun (written_spin_partial_matrix_apply (A j) (writtenSpinPartial j z)
      (hA j) (H j) i x) a
    have H2 := congrFun (written_spin_partial_matrix_apply B z hB hz i x) a
    simp only [writtenSpinPartial,Pi.add_apply] at H1 H2
    simp_rw [H1,H2]
    simp only [Finset.sum_add_distrib,Pi.add_apply,Finset.sum_apply]
    ring
  change (∑ i,spinMatrixApply (A i x) (writtenSpinPartial i (writtenSpinDirac A B z) x))+
    spinMatrixApply (B x) (writtenSpinDirac A B z x)=_
  simp_rw [W,spinMatrixApply_add,spinMatrixApply_sum]
  simp only [writtenSpinDiracLowerSquared,spinMatrixApply_add,spinMatrixApply_sum,Finset.sum_add_distrib]
  abel

#print axioms written_spin_mixed_symm
#print axioms written_spin_dirac_square_actual_jet
end
end EMClassification.Tod3.SpinClifford
