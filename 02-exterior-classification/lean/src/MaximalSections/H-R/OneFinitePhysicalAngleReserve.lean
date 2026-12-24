import C30RTod5ActualCompactClockReserveR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rTod5_adding_one_global_height_origin_does_not_change_the_actual_clock_covector
    (c : ℝ) :
    graphActualClockCovector (fun q=>axisRead 0 q+c)=graphActualClockCovector (axisRead 0) := by
  funext x i
  unfold graphActualClockCovector chartPartial
  have C : HasFDerivAt (fun q : SpaceTimeModel=>axisRead 0 q+c) (axisRead 0) x :=
    (axisRead 0).hasFDerivAt.add_const c
  rw [C.fderiv,ContinuousLinearMap.fderiv]

private theorem c30rTod5_exact_angle_reserve_survives_uniform_bounds_and_one_global_clock_origin
    (G : Cov2) (x : SpaceTimeModel) (a b L A B Λ c : ℝ)
    (h : C30RLead14OriginalWeightedReserve G (axisRead 0) x a b 1 L)
    (aA : a≤A) (bB : b≤B) (ℓL : Λ≤L) (ℓ0 : 0<Λ) :
    C30RLead14OriginalWeightedReserve G (fun q=>axisRead 0 q+c) x A B 1 Λ := by
  have E := c30rTod5_adding_one_global_height_origin_does_not_change_the_actual_clock_covector c
  have q : graphActualClockSquare G (fun q=>axisRead 0 q+c) x=graphActualClockSquare G (axisRead 0) x := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [E]
  refine ⟨h.a0.trans aA,h.b0.trans bB,zero_le_one,ℓ0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [q]
    exact ℓL.trans h.hL
  · exact fun i j=>(h.gVal i j).trans aA
  · exact fun i j=>(h.invVal i j).trans bB
  · exact fun i a j=>(h.gFirst i a j).trans aA
  · exact fun i j a b=>(h.gSecond i j a b).trans aA
  · intro i
    rw [E]
    exact h.clockVal i
  · intro i j
    rw [E]
    exact h.clockFirst i j
  · intro i j k
    rw [E]
    exact h.clockSecond i j k

/-- A finite genuine buffered atlas pays all orders 2/0/3 of the
weighted estimate with *one* numerical reserve. The constants stay
independent of the actual graph and of a change of height origin
τ+c; in each true room the clock and the metric stay literal. -/
theorem c30rTod5_a_finite_family_of_actual_compact_rooms_gives_one_graph_independent_temporal_reserve
    {I : Type*} [Fintype I]
    (G : I→ℝ→Cov2) (O K : I→Set (ℝ×SpaceTimeModel))
    (Oo : ∀ i,IsOpen (O i)) (Kc : ∀ i,IsCompact (K i)) (KO : ∀ i,K i⊆O i)
    (S : ∀ i a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G i z.1 z.2 a b) (O i))
    (D : ∀ i z,z∈O i→IsUnit (G i z.1 z.2).det)
    (T : ∀ i z,z∈O i→(G i z.1 z.2)⁻¹ 0 0<0) :
    ∃ A B L : ℝ,0≤A ∧ 0≤B ∧ 0<L ∧ ∀ c i z,z∈K i→
      C30RLead14OriginalWeightedReserve (G i z.1) (fun q=>axisRead 0 q+c) z.2 A B 1 L := by
  classical
  choose a b ℓ a0 b0 ℓ0 R using (fun i=>
    c30rTod5_the_genuine_buffered_joint_temporal_metric_pays_the_full_old_angle_reserve
      (G i) (O i) (K i) (Oo i) (Kc i) (KO i) (S i) (D i) (T i))
  let A := ∑ i : I,a i
  let B := ∑ i : I,b i
  let d := 1+∑ i : I,(ℓ i)⁻¹
  have d0 : 0<d := by
    dsimp only [d]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>inv_nonneg.mpr (ℓ0 i).le))
  refine ⟨A,B,d⁻¹,Finset.sum_nonneg (fun i _=>a0 i),Finset.sum_nonneg (fun i _=>b0 i),
    inv_pos.mpr d0,?_⟩
  intro c i z Z
  have aA : a i≤A := Finset.single_le_sum (fun k _=>a0 k) (Finset.mem_univ i)
  have bB : b i≤B := Finset.single_le_sum (fun k _=>b0 k) (Finset.mem_univ i)
  have cL : (ℓ i)⁻¹≤d := (Finset.single_le_sum (fun k _=>inv_nonneg.mpr (ℓ0 k).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have Lℓ : d⁻¹≤ℓ i := by
    have X := (inv_le_inv₀ d0 (inv_pos.mpr (ℓ0 i))).mpr cL
    simpa only [inv_inv] using X
  exact c30rTod5_exact_angle_reserve_survives_uniform_bounds_and_one_global_clock_origin
    (G i z.1) z.2 (a i) (b i) (ℓ i) A B d⁻¹ c (R i z Z) aA bB Lℓ (inv_pos.mpr d0)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_a_finite_family_of_actual_compact_rooms_gives_one_graph_independent_temporal_reserve
