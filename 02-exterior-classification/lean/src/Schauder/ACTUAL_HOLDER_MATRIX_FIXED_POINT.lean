import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_GEOMETRIC_LIMIT_R2
/-! The C30R Hölder fixed point is constructed by a geometric
actual sequence. The contraction estimate is on both the
supremum and the SAME α-seminorm of the difference. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

abbrev ActualNewtonMatrixField := SpaceModel→Ix3→Ix3→ℝ

theorem actualNewton_boundedHolder_fixed_point
    (T : ActualNewtonMatrixField→ActualNewtonMatrixField) (α q D : ℝ)
    (hQ : 0≤q) (hQ₁ : q<1) (hD : 0≤D)
    (start : actualNewtonHolderMatrixBound α D (T 0))
    (preserve : ∀ U : ActualNewtonMatrixField, (∃ C≥0,actualNewtonHolderMatrixBound α C U) →
      ∃ C≥0,actualNewtonHolderMatrixBound α C (T U))
    (diff : ∀ U V : ActualNewtonMatrixField,∀ a b d : ℝ,0≤d →
      actualNewtonHolderMatrixBound α a U → actualNewtonHolderMatrixBound α b V →
      actualNewtonHolderMatrixBound α d (U-V) →
      actualNewtonHolderMatrixBound α (q*d) (T U-T V)) :
    ∃ U : ActualNewtonMatrixField,T U=U ∧ actualNewtonHolderMatrixBound α (D/(1-q)) U := by
  let P : ℕ→ActualNewtonMatrixField := Nat.rec 0 (fun _ U=>T U)
  have p (n : ℕ) : ∃ C≥0,actualNewtonHolderMatrixBound α C (P n) := by
    induction n with
    | zero => exact ⟨0,le_rfl,by simp [P,actualNewtonHolderMatrixBound]⟩
    | succ n ih =>
      change ∃ C≥0,actualNewtonHolderMatrixBound α C (T (P n))
      exact preserve _ ih
  have step (n : ℕ) : actualNewtonHolderMatrixBound α (D*q^n) (P (n+1)-P n) := by
    induction n with
    | zero => simpa [P] using start
    | succ n ih =>
      obtain ⟨a,_,ha⟩ := p (n+1)
      obtain ⟨b,_,hb⟩ := p n
      have Q := diff (P (n+1)) (P n) a b (D*q^n) (by positivity) ha hb ih
      change actualNewtonHolderMatrixBound α (D*q^(n+1)) (T (P (n+1))-T (P n))
      rwa [show D*q^(n+1)=q*(D*q^n) by rw [pow_succ]; ring]
  obtain ⟨U,lim,err⟩ := actualNewton_Holder_matrix_geometric_chain P α D q hD hQ hQ₁ step
  have H : actualNewtonHolderMatrixBound α (D/(1-q)) U := by simpa [P] using err 0
  refine ⟨U,?_,H⟩
  funext x i j
  have d₀ : Tendsto (fun n=>q*(D*q^n/(1-q))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hQ hQ₁).const_mul D).div_const (1-q)).const_mul q
  have b' (n : ℕ) : |T U x i j-P (n+1) x i j|≤q*(D*q^n/(1-q)) := by
    obtain ⟨C,_,hC⟩ := p n
    have h := diff U (P n) _ C _ (div_nonneg (by positivity) (by linarith only [hQ₁])) H hC (err n)
    exact h.1 x i j
  have S : Tendsto (fun n=>P (n+1) x i j) atTop (𝓝 (U x i j)) :=
    (lim x i j).comp (tendsto_add_atTop_nat 1)
  have C : Tendsto (fun _ : ℕ=>T U x i j) atTop (𝓝 (T U x i j)) := tendsto_const_nhds
  have A := (C.sub S).abs
  have E : |T U x i j-U x i j|≤0 := le_of_tendsto_of_tendsto A d₀ (Eventually.of_forall b')
  exact sub_eq_zero.mp (abs_nonpos_iff.mp E)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_boundedHolder_fixed_point
