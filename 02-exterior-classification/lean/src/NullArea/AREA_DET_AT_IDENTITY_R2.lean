import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter Function
open scoped BigOperators
namespace EMClassification
noncomputable section

variable {ι : Type*} [DecidableEq ι]

theorem det_prod_differentiable {F : ι → ℝ → ℝ} {t : ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) t) :
    DifferentiableAt ℝ (fun u => ∏ i ∈ s, F i u) t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem det_prod_deriv_at_ones {F : ι → ℝ → ℝ} {D : ι → ℝ} {t : ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, HasDerivAt (F i) (D i) t)
    (h₁ : ∀ i ∈ s, F i t = 1) :
    HasDerivAt (fun u => ∏ i ∈ s, F i u) (∑ i ∈ s, D i) t := by
  induction s using Finset.induction_on with
  | empty => exact hasDerivAt_const t (1:ℝ)
  | @insert i s hi ih =>
    have hA := h i (Finset.mem_insert_self i s)
    have hB := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h₁ j (Finset.mem_insert_of_mem hj))
    have hv : (∏ j ∈ s, F j t) = 1 :=
      Finset.prod_eq_one (fun j hj => h₁ j (Finset.mem_insert_of_mem hj))
    have hM := hA.mul hB
    change HasDerivAt (fun u => F i u * ∏ j ∈ s, F j u)
      (D i * (∏ j ∈ s, F j t) + F i t * ∑ j ∈ s, D j) t at hM
    rw [h₁ i (Finset.mem_insert_self i s),hv,mul_one,one_mul] at hM
    simpa only [Finset.prod_insert hi,Finset.sum_insert hi] using hM

theorem det_prod_deriv_at_two_zeros {F : ι → ℝ → ℝ} {t : ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) t)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hzI : F i t = 0) (hzJ : F j t = 0) :
    HasDerivAt (fun u => ∏ i ∈ s, F i u) 0 t := by
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  let B := (s.erase i).erase j
  have hB : DifferentiableAt ℝ (fun u => ∏ k ∈ B, F k u) t :=
    det_prod_differentiable B (fun k hk => h k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
  have h₀ : HasDerivAt (fun u => F i u * F j u) 0 t := by
    have hM := (h i hi).hasDerivAt.mul (h j hj).hasDerivAt
    change HasDerivAt (fun u => F i u * F j u) _ t at hM
    simpa only [hzI,hzJ,zero_mul,mul_zero,add_zero] using hM
  have hp := h₀.mul hB.hasDerivAt
  change HasDerivAt (fun u => (F i u * F j u) * ∏ k ∈ B, F k u) _ t at hp
  have hprod : (fun u => ∏ k ∈ s, F k u) = (fun u => (F i u * F j u) * ∏ k ∈ B, F k u) := by
    funext u
    rw [← Finset.insert_erase hi,Finset.prod_insert (Finset.notMem_erase _ _)]
    conv_lhs => rw [← Finset.insert_erase hj',Finset.prod_insert (Finset.notMem_erase _ _)]
    dsimp only [B]
    rw [mul_assoc]
  rw [hprod]
  simpa only [Pi.mul_apply,hzI,zero_mul,mul_zero,add_zero] using hp

variable [Fintype ι]

/-- Jacobi's determinant derivative at the identity. Every
nonidentity permutation has at least two vanishing factors, and
therefore contributes no first derivative. -/
theorem det_deriv_at_identity {A : ℝ → Matrix ι ι ℝ}
    {D : Matrix ι ι ℝ} {t : ℝ} (hId : A t = 1)
    (h : ∀ i j, HasDerivAt (fun r => A r i j) (D i j) t) :
    HasDerivAt (fun r => (A r).det) (∑ i, D i i) t := by
  classical
  let Dp := fun σ : Equiv.Perm ι => if σ = 1 then ∑ i, D i i else 0
  have hterm (σ : Equiv.Perm ι) :
      HasDerivAt (fun r => ∏ i, A r (σ i) i) (Dp σ) t := by
    by_cases he : σ = 1
    · subst σ
      have hd := det_prod_deriv_at_ones (F:=fun i r => A r i i) (D:=fun i => D i i)
        Finset.univ (fun i _ => h i i) (fun i _ => by simp [hId])
      simpa [Dp] using hd
    · have hm : ∃ i, σ i ≠ i := by
        by_contra! hfix
        apply he
        ext i
        exact hfix i
      obtain ⟨i,hi⟩ := hm
      have hj : σ (σ i) ≠ σ i := fun h' => hi (σ.injective h')
      have hzero (k : ι) (hk : σ k ≠ k) : A t (σ k) k = 0 := by
        rw [hId,Matrix.one_apply,ite_eq_right hk]
      have hz := det_prod_deriv_at_two_zeros (F:=fun k r => A r (σ k) k) Finset.univ
        (fun k _ => (h (σ k) k).differentiableAt)
        (Finset.mem_univ i) (Finset.mem_univ (σ i)) hi.symm (hzero i hi) (hzero (σ i) hj)
      simpa only [Dp,ite_eq_right he] using hz
  let sign := fun σ : Equiv.Perm ι => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum : HasDerivAt (fun r => ∑ σ : Equiv.Perm ι, sign σ * ∏ i, A r (σ i) i)
      (∑ σ : Equiv.Perm ι, sign σ * Dp σ) t :=
    HasDerivAt.fun_sum (fun σ _ => (hterm σ).const_mul (sign σ))
  convert hsum using 1
  · funext z
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul,sign]
  · simp [Dp,sign]

end
end EMClassification

#print axioms EMClassification.det_prod_deriv_at_ones
#print axioms EMClassification.det_prod_deriv_at_two_zeros
#print axioms EMClassification.det_deriv_at_identity
