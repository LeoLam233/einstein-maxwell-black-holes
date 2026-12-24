import TOD2_NORM_CURVATURE
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Real Lorentz-frame contraction of the same Gauss slots. This
is the exact Hamiltonian factor for the manuscript convention
Ric=2 T and four independent Maxwell components. -/
namespace EMClassification
open scoped BigOperators
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 2500000

theorem norm_cut_hamiltonian_trace_from_gauss (R : KillingTailCurvature)
    (Ric : Fin 4→Fin 4→ℝ) (K Rₕ : Fin 3→Fin 3→ℝ)
    (cRic : ∀i:Fin 4,Ric i i= -R 0 i 0 i+∑j:Fin 3,R j.succ i j.succ i)
    (r0 : R 0 0 0 0=0)
    (rpair : ∀i:Fin 3,R i.succ 0 i.succ 0=R 0 i.succ 0 i.succ)
    (st : -(Ric 0 0)+(∑i:Fin 3,Ric i.succ i.succ)=0)
    (Ks : ∀i j,K i j=K j i)
    (gauss : ∀i j:Fin 3,R i.succ j.succ i.succ j.succ=
      Rₕ i j+K i i*K j j-K i j*K j i) :
    2*Ric 0 0=(∑i,∑j,Rₕ i j)+(∑i,K i i)^2-(∑i,∑j,(K i j)^2) := by
  let s : ℝ := ∑i:Fin 3,∑j:Fin 3,R i.succ j.succ i.succ j.succ
  have H : Ric 0 0=∑j:Fin 3,R 0 j.succ 0 j.succ := by
    rw [cRic,r0,neg_zero,zero_add]
    simp only [rpair]
  have E : (∑i:Fin 3,Ric i.succ i.succ)= -(Ric 0 0)+s := by
    simp only [cRic,Finset.sum_add_distrib,Finset.sum_neg_distrib,←H]
    unfold s
    rw [Finset.sum_comm]
  have Q : (∑i:Fin 3,∑j:Fin 3,K i i*K j j)=(∑i,K i i)^2 := by
    simp only [←Finset.mul_sum,←Finset.sum_mul,pow_two]
  have U (i j : Fin 3) : K i j*K j i=(K i j)^2 := by
    rw [Ks j i,pow_two]
  have I : s=(∑i,∑j,Rₕ i j)+(∑i,K i i)^2-(∑i,∑j,(K i j)^2) := by
    unfold s
    simp only [gauss,U,Finset.sum_add_distrib,Finset.sum_sub_distrib,Q]
  exact (by linarith only [E,st] : 2*Ric 0 0=s).trans I

theorem norm_cut_hamiltonian_maxwell_slot_price (F : Fin 4→Fin 4→ℝ) (K Rₕ : Fin 3→Fin 3→ℝ)
    (A B : ℝ) (hB : 0≤B)
    (hR : ∀i j, |Rₕ i j|≤A) (hK : ∀i j,|K i j|≤B)
    (constraint : (∑i,∑j,(F i j)^2)=(∑i,∑j,Rₕ i j)+(∑i,K i i)^2-(∑i,∑j,(K i j)^2))
    (a b : Fin 4) :
    (F a b)^2≤9*(A+B^2) := by
  have p₁ : (F a b)^2≤∑j,(F a j)^2 :=
    Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ b)
  have p₂ : (∑j,(F a j)^2)≤∑i,∑j,(F i j)^2 :=
    Finset.single_le_sum (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.mem_univ a)
  have r : (∑i,∑j,Rₕ i j)≤9*A := by
    calc
      _ ≤ ∑_i:Fin 3,∑_j:Fin 3,A :=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>(le_abs_self _).trans (hR i j)))
      _ = _ := by simp;ring
  have b : |(∑i,K i i)|≤3*B := by
    calc
      _ ≤ ∑i,|K i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_i:Fin 3,B := Finset.sum_le_sum (fun i _=>hK i i)
      _ = _ := by simp
  have h : (∑i,K i i)^2≤9*B^2 := by
    have w := mul_nonneg (sub_nonneg.mpr b) (add_nonneg (by positivity : 0≤3*B) (abs_nonneg (∑i,K i i)))
    nlinarith only [w,sq_abs (∑i,K i i)]
  have z : 0≤∑i,∑j,(K i j)^2 := Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  nlinarith only [p₁,p₂,r,h,z,constraint]

end
end EMClassification
#print axioms EMClassification.norm_cut_hamiltonian_trace_from_gauss
#print axioms EMClassification.norm_cut_hamiltonian_maxwell_slot_price
