import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! Geometric convergence simultaneously in the two real
Hölder prices. This keeps the same matrix at every x and every
slot, and never weakens from α to a smaller Hölder exponent. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualNewton_Holder_matrix_geometric_chain
    (P : ℕ→SpaceModel→Ix3→Ix3→ℝ) (α D q : ℝ) (hD : 0≤D) (hq : 0≤q) (hq₁ : q<1)
    (step : ∀ n,actualNewtonHolderMatrixBound α (D*q^n) (P (n+1)-P n)) :
    ∃ U : SpaceModel→Ix3→Ix3→ℝ,
      (∀ x i j,Tendsto (fun n=>P n x i j) atTop (𝓝 (U x i j))) ∧
      ∀ n,actualNewtonHolderMatrixBound α (D*q^n/(1-q)) (U-P n) := by
  have hQ : 0<1-q := by linarith only [hq₁]
  let A := fun n=>D*q^n/(1-q)
  have pA (n : ℕ) : 0≤A n := div_nonneg (mul_nonneg hD (pow_nonneg hq _)) hQ.le
  have A₀ : Tendsto A atTop (𝓝 0) := by
    simpa only [A,mul_zero,zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul D).div_const (1-q)
  have chain (n k : ℕ) :
      actualNewtonHolderMatrixBound α (A n-A (n+k)) (P (n+k)-P n) := by
    induction k with
    | zero => simp [actualNewtonHolderMatrixBound]
    | succ k ih =>
      have e : A (n+k)+ -(A (n+(k+1)))=D*q^(n+k) := by
        dsimp only [A]
        rw [←Nat.add_assoc,pow_succ]
        field_simp [hQ.ne']
        ring
      have H : A n-A (n+k)+D*q^(n+k)=A n-A (n+(k+1)) := by linarith only [e]
      have n' : n+(k+1)=n+k+1 := (Nat.add_assoc _ _ _).symm
      have s := step (n+k)
      constructor
      · intro x i j
        have r : P (n+(k+1)) x i j-P n x i j=
            (P (n+k) x i j-P n x i j)+(P (n+k+1) x i j-P (n+k) x i j) := by rw [n']; ring
        change |P (n+(k+1)) x i j-P n x i j|≤_
        rw [r]
        exact ((abs_add_le _ _).trans (add_le_add (ih.1 x i j) (s.1 x i j))).trans_eq H
      · intro x y i j
        have r : ((P (n+(k+1)) x i j-P n x i j)-(P (n+(k+1)) y i j-P n y i j))=
            ((P (n+k) x i j-P n x i j)-(P (n+k) y i j-P n y i j))+
            ((P (n+k+1) x i j-P (n+k) x i j)-(P (n+k+1) y i j-P (n+k) y i j)) := by rw [n']; ring
        change |(P (n+(k+1)) x i j-P n x i j)-(P (n+(k+1)) y i j-P n y i j)|≤_
        rw [r]
        refine (abs_add_le _ _).trans ((add_le_add (ih.2 x y i j) (s.2 x y i j)).trans_eq ?_)
        rw [←add_mul,H]
  have uni (n m : ℕ) (hm : n≤m) :
      actualNewtonHolderMatrixBound α (A n) (P m-P n) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    have Q : A n-A (n+k)≤A n := sub_le_self _ (pA _)
    exact ⟨fun x i j=>(chain n k).1 x i j |>.trans Q,
      fun x y i j=>((chain n k).2 x y i j).trans
        (mul_le_mul_of_nonneg_right Q (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have cu (x : SpaceModel) (i j : Ix3) : CauchySeq (fun n=>P n x i j) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (A₀ (Iio_mem_nhds hε))
    refine ⟨N,?_⟩
    intro m hm n hn
    rw [Real.dist_eq]
    rcases le_total m n with hmn|hnm
    · rw [abs_sub_comm]
      exact (uni m n hmn).1 x i j |>.trans_lt (hN m hm)
    · exact (uni n m hnm).1 x i j |>.trans_lt (hN n hn)
  choose U hU using fun x i j=>cauchySeq_tendsto_of_complete (cu x i j)
  refine ⟨U,hU,?_⟩
  intro n
  constructor
  · intro x i j
    exact le_of_tendsto (((hU x i j).sub tendsto_const_nhds).abs)
      ((eventually_ge_atTop n).mono (fun m hm=>(uni n m hm).1 x i j))
  · intro x y i j
    have X : Tendsto (fun _ : ℕ=>P n x i j) atTop (𝓝 (P n x i j)) := tendsto_const_nhds
    have Y : Tendsto (fun _ : ℕ=>P n y i j) atTop (𝓝 (P n y i j)) := tendsto_const_nhds
    have t := (((hU x i j).sub X).sub ((hU y i j).sub Y)).abs
    exact le_of_tendsto t ((eventually_ge_atTop n).mono (fun m hm=>(uni n m hm).2 x y i j))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_Holder_matrix_geometric_chain
