import TOD4_GRAPH_ACTUAL_CHRISTOFFEL_JET_PRICES_R4

/-! Original Einstein Ricci tensor price in all four slots.
There is no normalization to the graph normal here; the observer
coordinate boxes can consume this raw original field estimate. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_ricci_from_christoffel_prices
    (G : Cov2) (x : SpaceTimeModel) (i j : Ix4) (A B : ℝ)
    (hA : 0≤A) (hΓ : ∀ a b c,|christoffel G x a b c|≤A)
    (hD : ∀ a b c k,|chartPartial (fun y=>christoffel G y a b c) x k|≤B) :
    |ricci G x i j|≤8*B+32*A^2 := by
  let p (k : Ix4) := chartPartial (fun y=>christoffel G y k i j) x k
  let q (k : Ix4) := chartPartial (fun y=>christoffel G y k i k) x j
  have hPair (a b c d e f : Ix4) : |christoffel G x a b c*christoffel G x d e f|≤A^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hΓ a b c) (hΓ d e f) (abs_nonneg _) hA
  let z (k l : Ix4) := christoffel G x k k l*christoffel G x l i j-
    christoffel G x k j l*christoffel G x l i k
  have hz (k l : Ix4) : |z k l|≤2*A^2 :=
    ((abs_sub _ _).trans (add_le_add (hPair k k l l i j) (hPair k j l l i k))).trans_eq (by ring)
  have hp (k : Ix4) : |p k-q k|≤2*B :=
    ((abs_sub _ _).trans (add_le_add (hD k i j k) (hD k i k j))).trans_eq (by ring)
  have hSumZ (k : Ix4) : |∑ l : Ix4,z k l|≤8*A^2 := by
    calc
      _ ≤ ∑ l : Ix4,|z k l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Ix4,(2*A^2) := Finset.sum_le_sum (fun l _=>hz k l)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have R (k : Ix4) : |p k-q k+(∑ l : Ix4,z k l)|≤2*B+8*A^2 :=
    (abs_add_le _ _).trans (add_le_add (hp k) (hSumZ k))
  change |∑ k : Ix4,(p k-q k+(∑ l : Ix4,z k l))|≤_
  calc
    _ ≤ ∑ k : Ix4,|p k-q k+(∑ l : Ix4,z k l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Ix4,(2*B+8*A^2) := Finset.sum_le_sum (fun k _=>R k)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_ricci_from_christoffel_prices