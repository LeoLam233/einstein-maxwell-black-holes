import TOD2_NORM_ORIGINAL_LOWER_MOVING_CONE_R2

/-! Quantitative readout of the same original lower Killing
rows in the actual asymptotic inverse metric. Uniform closeness
of the field implies actual uniform closeness of g(T,T),
without replacing h spontaneously by the flat metric. -/
namespace EMClassification
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1700000

theorem norm_original_lower_pair_matrix_lipschitz
    (g : Matrix Ix3 Ix3 ℝ) (z p : Ix4→ℝ) (C ε η : ℝ)
    (hC : 0≤C)
    (hg : ∀i j:Ix3,|g i j-(if i=j then 1 else 0)|≤ε)
    (hz : ∀a,|z a|≤C) (hp : ∀a,|p a|≤C) (close : ∀a,|z a-p a|≤η) :
    |normOriginalLowerConePair g z-
      normOriginalLowerConePair (fun i j=>if i=j then 1 else 0) p|≤9*ε*C^2+8*C*η := by
  let H := fun i j:Ix3=>(g i j-(if i=j then 1 else 0))*z i.succ*z j.succ
  let V := fun a:Ix4=>(z a)^2-(p a)^2
  let R := normOriginalLowerConePair g z
  let P := normOriginalLowerConePair (fun i j=>if i=j then 1 else 0) p
  have E (a : Ix4) : |V a|≤2*C*η := by
    unfold V
    rw [show z a^2-p a^2=(z a+p a)*(z a-p a) by ring,abs_mul]
    have U : |z a+p a|≤2*C := (abs_add_le _ _).trans (by linarith only [hz a,hp a])
    exact mul_le_mul U (close a) (abs_nonneg _) (by positivity)
  have H₁ (i j:Ix3) : |H i j|≤ε*C^2 := by
    unfold H
    rw [abs_mul,abs_mul]
    have h0 : 0≤ε := (abs_nonneg _).trans (hg i j)
    calc
      _≤(ε*C)*C := mul_le_mul
        (mul_le_mul (hg i j) (hz i.succ) (abs_nonneg _) h0)
        (hz j.succ) (abs_nonneg _) (mul_nonneg h0 hC)
      _=_ := by ring
  have H₂ : |∑i,∑j,H i j|≤9*ε*C^2 := by
    calc
      _≤∑i:Ix3,|∑j:Ix3,H i j| := Finset.abs_sum_le_sum_abs _ _
      _≤∑_i:Ix3,3*(ε*C^2) := Finset.sum_le_sum (fun i _=>
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (fun j _=>H₁ i j)).trans_eq (by simp)))
      _=_ := by simp;ring
  have V₂ : |∑i:Ix3,V i.succ|≤3*(2*C*η) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _=>E i.succ)).trans_eq (by simp))
  have G : R-P=-V 0+(∑i:Ix3,V i.succ)+(∑i:Ix3,∑j:Ix3,H i j) := by
    have diag (w : Ix4→ℝ) : (∑i:Ix3,∑j:Ix3,(if i=j then 1 else 0)*w i.succ*w j.succ)=
        ∑i:Ix3,(w i.succ)^2 := by simp [ite_mul,pow_two]
    have S : (∑i:Ix3,∑j:Ix3,g i j*z i.succ*z j.succ)=
        (∑i:Ix3,∑j:Ix3,H i j)+(∑i:Ix3,(z i.succ)^2) := by
      rw [←diag z,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold H
      ring
    unfold R P V normOriginalLowerConePair
    rw [S,diag p,Finset.sum_sub_distrib]
    ring
  change |R-P|≤_
  rw [G]
  have Z := (abs_add_le (-V 0+(∑i:Ix3,V i.succ)) (∑i:Ix3,∑j:Ix3,H i j)).trans
    (add_le_add (abs_add_le (-V 0) (∑i:Ix3,V i.succ)) le_rfl)
  rw [abs_neg] at Z
  exact Z.trans (by linarith only [E 0,V₂,H₂])

end
end EMClassification
#print axioms EMClassification.norm_original_lower_pair_matrix_lipschitz

