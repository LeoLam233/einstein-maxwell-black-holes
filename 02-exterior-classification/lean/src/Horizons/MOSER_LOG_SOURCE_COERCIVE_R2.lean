import TOD6_HORIZON_LOG_FLUX_COERCIVE_R6
import TOD6_HORIZON_LOG_CHAIN_RULE_R4

open Set Function
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- Coercivity for the precise C30R lower-order source, with its
zero-order term and the original bounded drift. -/
theorem horizon_moser_log_source_coercive
    {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (Dv b c : ι → ℝ) {v τ d c₀ B J D : ℝ}
    (hv : 0 ≤ v) (hτ : 0 < τ) (hc₀ : 0 < c₀)
    (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hb : ∀ i, |b i| ≤ B) (hc : ∀ i, |c i| ≤ J) (hd : |d| ≤ D) :
    let Dz := fun i => -(Dv i)/(v+τ)
    let P := fun i => -((∑ j, A i j*Dv j)+b i*v)/(v+τ)
    (c₀*(∑ i, Dz i^2) ≤ ∑ i, (∑ j, A i j*Dz j)*Dz i) →
    (c₀/2)*(∑ i, Dz i^2)- ((Fintype.card ι : ℝ)*(B+J)^2/(2*c₀)+D) ≤
      (∑ i, (P i+c i)*Dz i)-d*v/(v+τ) := by
  dsimp only
  intro hA
  let Dz := fun i => -(Dv i)/(v+τ)
  let P := fun i => -((∑ j, A i j*Dv j)+b i*v)/(v+τ)
  let Jv := fun i => -(b i*v)/(v+τ)
  have hDen : 0 < v+τ := add_pos_of_nonneg_of_pos hv hτ
  have hId (i : ι) : P i = (∑ j, A i j*Dz j)+Jv i := by
    dsimp only [P,Dz,Jv]
    have hSum : (∑ j, A i j*(-Dv j/(v+τ))) = -(∑ j, A i j*Dv j)/(v+τ) := by
      calc
        _ = ∑ j, -(A i j*Dv j)/(v+τ) := Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [← Finset.sum_div,Finset.sum_neg_distrib]
    rw [hSum]
    ring
  have hJv (i : ι) : |Jv i| ≤ B := by
    have hF : v/(v+τ) ≤ 1 := (div_le_one hDen).mpr (le_add_of_nonneg_right hτ.le)
    have hp : 0 ≤ v/(v+τ) := div_nonneg hv hDen.le
    have h1 : Jv i = (-b i)*(v/(v+τ)) := by dsimp [Jv]; ring
    rw [h1,abs_mul,abs_neg,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right (hb i) hp).trans (mul_le_of_le_one_right hB hF)
  have hJB (i : ι) : |Jv i+c i| ≤ B+J := (abs_add_le _ _).trans (add_le_add (hJv i) (hc i))
  have hCoer := horizon_log_flux_coercive A Dz (fun i => Jv i+c i) hc₀ (add_nonneg hB hJ) hJB hA
  have hdU : d*v/(v+τ) ≤ D := by
    have hd₀ : 0 ≤ D := (abs_nonneg _).trans hd
    calc
      d*v/(v+τ) = d*(v/(v+τ)) := by ring
      _ ≤ D*(v/(v+τ)) := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) (div_nonneg hv hDen.le)
      _ ≤ D := mul_le_of_le_one_right hd₀ ((div_le_one hDen).mpr (le_add_of_nonneg_right hτ.le))
  have hS : (∑ i, ((∑ j, A i j*Dz j)+(Jv i+c i))*Dz i) =
      ∑ i, (P i+c i)*Dz i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hId]
    ring
  rw [hS] at hCoer
  linarith only [hCoer,hdU]

end
end EMClassification
#print axioms EMClassification.horizon_moser_log_source_coercive