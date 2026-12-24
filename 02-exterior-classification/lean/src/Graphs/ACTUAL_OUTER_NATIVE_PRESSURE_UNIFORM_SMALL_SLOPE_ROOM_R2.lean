import TOD4_GRAPH_ACTUAL_OUTER_SAME_PHYSICAL_PRESSURE_ANNULAR_DILATION_R2

open Set Filter Function Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- A fixed small slope room works for the exact scaled physical
pressure on all far annuli. The inverse orbit matrix and squared
scale use the actual fields, not a fixed comparison flux. -/
theorem actualOuter_native_scaled_pressure_uniform_small_slope_room
    (K : ℝ) (K1 : 1≤K) :
    ∃ ε>0,∀ (γ : Matrix Ix3 Ix3 ℝ) (Λ σ : ℝ) (θ p : Ix3→ℝ),
      (∀ i j,|γ⁻¹ i j|≤K) →
      (∀ w : Ix3→ℝ,0≤w ⬝ᵥ (γ⁻¹ *ᵥ w)) →
      Λ^2*σ^2≤K →
      (∀ i,|θ i|≤ε) →
      (∀ i,|p i|≤ε) →
      (1/2:ℝ)≤1-actualOuterNativePressureNormSquare γ Λ σ θ p ∧
      1-actualOuterNativePressureNormSquare γ Λ σ θ p≤1 := by
  have kp : 0<K := zero_lt_one.trans_le K1
  let ε := 1/(12*K)
  have ε0 : 0<ε := by dsimp only [ε]; positivity
  refine ⟨ε,ε0,fun γ Λ σ θ p inv pos scale shift slope=>?_⟩
  let w := p+θ
  have sq0 : 0≤Λ^2*σ^2 := by positivity
  have W (i : Ix3) : |w i|≤2*ε :=
    (abs_add_le _ _).trans ((add_le_add (slope i) (shift i)).trans_eq (by ring))
  have B : |w ⬝ᵥ (γ⁻¹ *ᵥ w)|≤36*K*ε^2 := by
    change |∑ i : Ix3,w i*(∑ j : Ix3,γ⁻¹ i j*w j)|≤_
    have rows (i : Ix3) : |∑ j : Ix3,γ⁻¹ i j*w j|≤3*(K*(2*ε)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑ _ : Ix3,K*(2*ε) := Finset.sum_le_sum (fun j _=>by
          rw [abs_mul]; exact mul_le_mul (inv i j) (W j) (abs_nonneg _) kp.le)
        _=_ := by simp
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑ _ : Ix3,(2*ε)*(3*(K*(2*ε))) := Finset.sum_le_sum (fun i _=>by
        rw [abs_mul]; exact mul_le_mul (W i) (rows i) (abs_nonneg _) (by positivity))
      _=_ := by simp; ring
  have LO : 0≤actualOuterNativePressureNormSquare γ Λ σ θ p := mul_nonneg sq0 (pos w)
  have N : actualOuterNativePressureNormSquare γ Λ σ θ p ≤ (1/4:ℝ) := by
    calc
      _≤K*(36*K*ε^2) := mul_le_mul scale ((le_abs_self _).trans B) (pos w) kp.le
      _=(1/4:ℝ) := by dsimp only [ε]; field_simp [kp.ne']; norm_num
  exact ⟨by linarith only [N],by linarith only [LO]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_scaled_pressure_uniform_small_slope_room