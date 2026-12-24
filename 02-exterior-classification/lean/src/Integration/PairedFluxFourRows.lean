import integration_tod3.PairedFluxFourBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! C30R L4700–4712: the actual four rows, with the geometric
coefficient of each row and no amalgamation of b and X yet. -/
namespace EMClassification.Tod3.PairedGeometry

noncomputable section

open scoped BigOperators

def shiftedVector (K : M3) (X P Q' C : V3) (r b σ η ζ : ℝ) : V3 :=
  matrixAt K X+r • P+r • ((-b) • Q'+σ • cross3 X Q')+
    (b*η) • C+(σ*ζ) • cross3 X C

theorem actual_four_weighted_rows (K : M3) (X P Q' C : V3) (r b σ η ζ D : ℝ)
    (symm : ∀ i j,K i j=K j i) (trace0 : K 0 0+K 1 1+K 2 2=0)
    (dp : 0 < D) :
    let J := 1+r^2
    let μ := r^2/J
    sq3 (shiftedVector K X P Q' C r b σ η ζ) ≤
      (matrixSq K/2+sq3 P+J*sq3 Q'+(D/J)*sq3 C)*
      (4*sq3 X/3+r^2+μ*(b^2+σ^2*sq3 X)+(J/D)*(b^2*η^2+σ^2*sq3 X*ζ^2)) := by
  dsimp only
  let J : ℝ := 1+r^2
  let v : Fin 4→V3 := ![matrixAt K X, r • P, r • ((-b) • Q'+σ • cross3 X Q'),
    (b*η) • C+(σ*ζ) • cross3 X C]
  let H : Fin 4→ℝ := ![matrixSq K/2, sq3 P, J*sq3 Q', (D/J)*sq3 C]
  let A : Fin 4→ℝ := ![4*sq3 X/3, r^2, (r^2/J)*(b^2+σ^2*sq3 X),
    (J/D)*(b^2*η^2+σ^2*sq3 X*ζ^2)]
  have j : 0<J := by dsimp [J]; positivity
  have x := norm_sq3_nonneg X
  have Hn (i : Fin 4) : 0≤H i := by
    fin_cases i
    · exact div_nonneg (matrixSq_nonneg _) (by norm_num)
    · exact norm_sq3_nonneg _
    · exact mul_nonneg j.le (norm_sq3_nonneg _)
    · exact mul_nonneg (div_nonneg dp.le j.le) (norm_sq3_nonneg _)
  have An (i : Fin 4) : 0≤A i := by
    fin_cases i
    · exact div_nonneg (mul_nonneg (by norm_num) x) (by norm_num)
    · exact sq_nonneg _
    · exact mul_nonneg (div_nonneg (sq_nonneg _) j.le)
        (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) x))
    · exact mul_nonneg (div_nonneg j.le dp.le) (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) x) (sq_nonneg _)))
  have row (i : Fin 4) : sq3 (v i)≤H i*A i := by
    fin_cases i
    · change sq3 (matrixAt K X) ≤ matrixSq K/2*(4*sq3 X/3)
      have b₀ := source_tracefree_shift_norm K X symm trace0
      nlinarith only [b₀]
    · change sq3 (r • P) ≤ sq3 P*r^2
      rw [sq3_smul,mul_comm]
    · change sq3 (r • ((-b) • Q'+σ • cross3 X Q')) ≤
          (J*sq3 Q')*((r^2/J)*(b^2+σ^2*sq3 X))
      rw [sq3_smul]
      have b₂ := mul_le_mul_of_nonneg_left (sq3_structured_map (-b) σ X Q') (sq_nonneg r)
      calc
        _ ≤ _ := b₂
        _ = _ := by field_simp [j.ne']
    · change sq3 ((b*η) • C+(σ*ζ) • cross3 X C) ≤
        ((D/J)*sq3 C)*((J/D)*(b^2*η^2+σ^2*sq3 X*ζ^2))
      calc
        _ ≤ _ := sq3_structured_map (b*η) (σ*ζ) X C
        _ = _ := by field_simp [j.ne',dp.ne']
  have out := sum_geometric_rows_sq v H A Hn An row
  have vv : (∑ i,v i) = shiftedVector K X P Q' C r b σ η ζ := by
    simp [v,shiftedVector,Fin.sum_univ_succ]
    abel
  simp only [vv] at out
  simpa [H,A,J,Fin.sum_univ_succ, add_assoc] using out

#print axioms actual_four_weighted_rows

end
end EMClassification.Tod3.PairedGeometry
