import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TOD2_NORM_ACTUAL_TRANSVERSE_GRAM_PRICE_R3
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The same actual asymptotic h is uniformly positive
as a Cartesian matrix. Hence b-sharp of the very same
covector may be formed; its unit normalization is genuine. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4420
set_option maxHeartbeats 2950000

theorem norm_actual_spatial_quadratic_positive_near_identity
    (h : Matrix (Fin 3) (Fin 3) ℝ)
    (n : ∀i j:Fin 3,|h i j-(if i=j then (1:ℝ) else 0)|≤1/12)
    (u : Fin 3→ℝ) :
    (3/4:ℝ)*(∑i:Fin 3,u i^2)≤u ⬝ᵥ (h *ᵥ u) := by
  let d : Matrix (Fin 3) (Fin 3) ℝ := fun i j=>h i j-(if i=j then 1 else 0)
  have t (i j:Fin 3) : -((1/12:ℝ)*((u i)^2+(u j)^2)/2)≤ u i*d i j*u j := by
    have a : |u i*u j|≤((u i)^2+(u j)^2)/2 := by
      have p := sq_nonneg (|u i|-|u j|)
      rw [abs_mul]
      nlinarith only [p,sq_abs (u i),sq_abs (u j)]
    have b : |u i*d i j*u j|≤(1/12)*((u i)^2+(u j)^2)/2 := by
      rw [show u i*d i j*u j=d i j*(u i*u j) by ring,abs_mul]
      exact (mul_le_mul (n i j) a (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (abs_le.mp b).1
  have total : (∑i:Fin 3,∑j:Fin 3,-((1/12:ℝ)*((u i)^2+(u j)^2)/2))≤
      ∑i:Fin 3,∑j:Fin 3,u i*d i j*u j :=
    Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>t i j))
  have exactPull : u ⬝ᵥ (h *ᵥ u)=(∑i:Fin 3,u i^2)+∑i:Fin 3,∑j:Fin 3,u i*d i j*u j := by
    change (∑i:Fin 3,u i*(∑j:Fin 3,h i j*u j))=_
    simp [d,Fin.sum_univ_succ]
    ring
  rw [exactPull]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at total ⊢
  linarith only [total]

theorem norm_actual_spatial_inverse_from_cartesian_near_identity
    (h : Matrix (Fin 3) (Fin 3) ℝ)
    (n : ∀i j:Fin 3,|h i j-(if i=j then (1:ℝ) else 0)|≤1/12)
    (b : Fin 3→ℝ) :
    ∃u:Fin 3→ℝ,h *ᵥ u=b := by
  have positive (u : Fin 3→ℝ) (ne : u≠0) : 0<u ⬝ᵥ (h *ᵥ u) := by
    have p := norm_actual_spatial_quadratic_positive_near_identity h n u
    have N : ∃i:Fin 3,u i≠0 := by
      by_contra! K
      exact ne (funext K)
    obtain ⟨i,hi⟩ := N
    have c : 0<∑i:Fin 3,u i^2 := (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _=>sq_nonneg (u j)) (Finset.mem_univ i))
    exact (mul_pos (by norm_num : (0:ℝ)<3/4) c).trans_le p
  let L := Matrix.mulVecLin h
  have inv : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro u hu
    have zero : h *ᵥ u=0 := LinearMap.mem_ker.mp hu
    rw [Submodule.mem_bot]
    by_contra bad
    have a := positive u bad
    rw [zero,dotProduct_zero] at a
    exact (lt_irrefl 0) a
  have surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L) rfl).mp inv
  exact surj b

end
end EMClassification
#print axioms EMClassification.norm_actual_spatial_quadratic_positive_near_identity
#print axioms EMClassification.norm_actual_spatial_inverse_from_cartesian_near_identity
